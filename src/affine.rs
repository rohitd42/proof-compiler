//! Linear equations modulo 2^64 (or 2^32) that a set of points satisfies.

/// Integers modulo 2^`bits`, held in the low bits.
#[derive(Clone, Copy)]
pub struct Ring {
    pub bits: u32,
}

impl Ring {
    fn cut(self, v: u64) -> u64 {
        if self.bits == 64 { v } else { v & ((1 << self.bits) - 1) }
    }

    /// Inverse of an odd number, by Newton's method: each step doubles the number
    /// of correct bits.
    fn inverse(self, a: u64) -> u64 {
        let mut x = a;
        for _ in 0..5 {
            x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
        }
        self.cut(x)
    }
}

/// All equations `sum(c[i] * p[i]) == 0` that hold for every point, reduced so
/// each has a leading coefficient of one in a column no other equation uses.
/// Columns listed first are solved for first. Equations that only restrict
/// divisibility are left out.
pub fn equations(ring: Ring, points: &[Vec<u64>], order: &[usize]) -> Vec<Vec<u64>> {
    let n = order.len();
    let mut m: Vec<Vec<u64>> = points.iter().map(|p| p.iter().map(|&v| ring.cut(v)).collect()).collect();
    // Column operations applied so far; `m` stays `points * v`.
    let mut v: Vec<Vec<u64>> = (0..n).map(|i| (0..n).map(|j| u64::from(i == j)).collect()).collect();
    let mut rank = 0;
    while rank < n {
        // The entry divisible by the fewest twos divides everything left.
        let best = (rank..m.len())
            .flat_map(|r| (rank..n).map(move |c| (r, c)))
            .filter(|&(r, c)| m[r][c] != 0)
            .min_by_key(|&(r, c)| m[r][c].trailing_zeros());
        let Some((r, c)) = best else { break };
        m.swap(rank, r);
        m.iter_mut().chain(v.iter_mut()).for_each(|row| row.swap(rank, c));
        let twos = m[rank][rank].trailing_zeros();
        let inv = ring.inverse(m[rank][rank] >> twos);
        for c in rank + 1..n {
            let f = ring.cut((m[rank][c] >> twos).wrapping_mul(inv));
            if f != 0 {
                m.iter_mut().chain(v.iter_mut()).for_each(|row| row[c] = ring.cut(row[c].wrapping_sub(f.wrapping_mul(row[rank]))));
            }
        }
        for r in rank + 1..m.len() {
            let f = ring.cut((m[r][rank] >> twos).wrapping_mul(inv));
            if f != 0 {
                let pivot = m[rank].clone();
                m[r].iter_mut().zip(&pivot).for_each(|(x, p)| *x = ring.cut(x.wrapping_sub(f.wrapping_mul(*p))));
            }
        }
        rank += 1;
    }
    // Columns of `v` past the rank map every point to zero.
    let mut rows: Vec<Vec<u64>> = (rank..n).map(|c| v.iter().map(|row| row[c]).collect()).collect();
    let mut out = vec![];
    for &c in order {
        let Some(at) = rows.iter().position(|r| r[c] & 1 == 1) else { continue };
        let mut row = rows.swap_remove(at);
        let inv = ring.inverse(row[c]);
        row.iter_mut().for_each(|x| *x = ring.cut(x.wrapping_mul(inv)));
        for other in rows.iter_mut().chain(out.iter_mut()) {
            let f: u64 = other[c];
            if f != 0 {
                other.iter_mut().zip(&row).for_each(|(x, p)| *x = ring.cut(x.wrapping_sub(f.wrapping_mul(*p))));
            }
        }
        out.push(row);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn holds(ring: Ring, eq: &[u64], p: &[u64]) -> bool {
        ring.cut(eq.iter().zip(p).fold(0u64, |s, (c, x)| s.wrapping_add(c.wrapping_mul(*x)))) == 0
    }

    #[test]
    fn finds_an_index_and_its_pointer() {
        // Columns: pointer, index, base, one. pointer = base + 4 * index.
        let points: Vec<Vec<u64>> = [(0, 100), (1, 100), (7, 5000), (9, u64::MAX - 3)]
            .iter()
            .map(|&(i, b): &(u64, u64)| vec![b.wrapping_add(4 * i), i, b, 1])
            .collect();
        let eqs = equations(Ring { bits: 64 }, &points, &[0, 1, 2, 3]);
        assert_eq!(eqs, vec![vec![1, 4u64.wrapping_neg(), u64::MAX, 0]]);
    }

    #[test]
    fn every_equation_holds_and_new_points_remove_some() {
        let mut seed = 7u64;
        let mut random = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed >> 20
        };
        for bits in [32, 64] {
            let ring = Ring { bits };
            let mut points: Vec<Vec<u64>> = vec![];
            let mut left = 5;
            for _ in 0..12 {
                points.push((0..4).map(|_| random() << (random() % 4)).chain([1]).collect());
                let eqs = equations(ring, &points, &[0, 1, 2, 3, 4]);
                assert!(eqs.len() < left || eqs.len() == left);
                left = eqs.len();
                assert!(eqs.iter().all(|e| points.iter().all(|p| holds(ring, e, p))));
            }
            assert_eq!(left, 0);
        }
    }
}
