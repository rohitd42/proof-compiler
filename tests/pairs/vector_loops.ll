target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @sum(ptr noundef readonly captures(none) %0, i64 noundef %1) local_unnamed_addr #0 {
  %3 = icmp eq i64 %1, 0
  br i1 %3, label %22, label %4

4:                                                ; preds = %2
  %5 = icmp ult i64 %1, 4
  br i1 %5, label %19, label %6

6:                                                ; preds = %4
  %7 = and i64 %1, -4
  br label %8

8:                                                ; preds = %8, %6
  %9 = phi i64 [ 0, %6 ], [ %14, %8 ]
  %10 = phi <4 x i32> [ zeroinitializer, %6 ], [ %13, %8 ]
  %11 = getelementptr inbounds nuw i32, ptr %0, i64 %9
  %12 = load <4 x i32>, ptr %11, align 4, !tbaa !5
  %13 = add <4 x i32> %12, %10
  %14 = add nuw i64 %9, 4
  %15 = icmp eq i64 %14, %7
  br i1 %15, label %16, label %8, !llvm.loop !9

16:                                               ; preds = %8
  %17 = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %13)
  %18 = icmp eq i64 %1, %7
  br i1 %18, label %22, label %19

19:                                               ; preds = %4, %16
  %20 = phi i64 [ 0, %4 ], [ %7, %16 ]
  %21 = phi i32 [ 0, %4 ], [ %17, %16 ]
  br label %24

22:                                               ; preds = %24, %16, %2
  %23 = phi i32 [ 0, %2 ], [ %17, %16 ], [ %29, %24 ]
  ret i32 %23

24:                                               ; preds = %19, %24
  %25 = phi i64 [ %30, %24 ], [ %20, %19 ]
  %26 = phi i32 [ %29, %24 ], [ %21, %19 ]
  %27 = getelementptr inbounds nuw i32, ptr %0, i64 %25
  %28 = load i32, ptr %27, align 4, !tbaa !5
  %29 = add i32 %28, %26
  %30 = add nuw i64 %25, 1
  %31 = icmp eq i64 %30, %1
  br i1 %31, label %22, label %24, !llvm.loop !14
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @mix(ptr noundef readonly captures(none) %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = icmp eq i32 %1, 0
  br i1 %3, label %24, label %4

4:                                                ; preds = %2
  %5 = zext i32 %1 to i64
  %6 = icmp ult i32 %1, 4
  br i1 %6, label %21, label %7

7:                                                ; preds = %4
  %8 = and i64 %5, 4294967292
  br label %9

9:                                                ; preds = %9, %7
  %10 = phi i64 [ 0, %7 ], [ %16, %9 ]
  %11 = phi <4 x i32> [ zeroinitializer, %7 ], [ %15, %9 ]
  %12 = getelementptr inbounds nuw i32, ptr %0, i64 %10
  %13 = load <4 x i32>, ptr %12, align 4, !tbaa !5
  %14 = mul <4 x i32> %13, splat (i32 3)
  %15 = xor <4 x i32> %14, %11
  %16 = add nuw i64 %10, 4
  %17 = icmp eq i64 %16, %8
  br i1 %17, label %18, label %9, !llvm.loop !15

18:                                               ; preds = %9
  %19 = tail call i32 @llvm.vector.reduce.xor.v4i32(<4 x i32> %15)
  %20 = icmp eq i64 %8, %5
  br i1 %20, label %24, label %21

21:                                               ; preds = %4, %18
  %22 = phi i64 [ 0, %4 ], [ %8, %18 ]
  %23 = phi i32 [ 0, %4 ], [ %19, %18 ]
  br label %26

24:                                               ; preds = %26, %18, %2
  %25 = phi i32 [ 0, %2 ], [ %19, %18 ], [ %32, %26 ]
  ret i32 %25

26:                                               ; preds = %21, %26
  %27 = phi i64 [ %33, %26 ], [ %22, %21 ]
  %28 = phi i32 [ %32, %26 ], [ %23, %21 ]
  %29 = getelementptr inbounds nuw i32, ptr %0, i64 %27
  %30 = load i32, ptr %29, align 4, !tbaa !5
  %31 = mul i32 %30, 3
  %32 = xor i32 %31, %28
  %33 = add nuw nsw i64 %27, 1
  %34 = icmp eq i64 %33, %5
  br i1 %34, label %24, label %26, !llvm.loop !16
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @bump(ptr noundef captures(none) %0, i64 noundef %1) local_unnamed_addr #1 {
  %3 = icmp eq i64 %1, 0
  br i1 %3, label %19, label %4

4:                                                ; preds = %2
  %5 = icmp ult i64 %1, 4
  br i1 %5, label %17, label %6

6:                                                ; preds = %4
  %7 = and i64 %1, -4
  br label %8

8:                                                ; preds = %8, %6
  %9 = phi i64 [ 0, %6 ], [ %13, %8 ]
  %10 = getelementptr inbounds nuw i32, ptr %0, i64 %9
  %11 = load <4 x i32>, ptr %10, align 4, !tbaa !5
  %12 = add <4 x i32> %11, splat (i32 5)
  store <4 x i32> %12, ptr %10, align 4, !tbaa !5
  %13 = add nuw i64 %9, 4
  %14 = icmp eq i64 %13, %7
  br i1 %14, label %15, label %8, !llvm.loop !17

15:                                               ; preds = %8
  %16 = icmp eq i64 %1, %7
  br i1 %16, label %19, label %17

17:                                               ; preds = %4, %15
  %18 = phi i64 [ 0, %4 ], [ %7, %15 ]
  br label %20

19:                                               ; preds = %20, %15, %2
  ret void

20:                                               ; preds = %17, %20
  %21 = phi i64 [ %25, %20 ], [ %18, %17 ]
  %22 = getelementptr inbounds nuw i32, ptr %0, i64 %21
  %23 = load i32, ptr %22, align 4, !tbaa !5
  %24 = add i32 %23, 5
  store i32 %24, ptr %22, align 4, !tbaa !5
  %25 = add nuw i64 %21, 1
  %26 = icmp eq i64 %25, %1
  br i1 %26, label %19, label %20, !llvm.loop !18
}

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.xor.v4i32(<4 x i32>) #2

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }

!llvm.module.flags = !{!0, !1, !2, !3}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!5 = !{!6, !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = distinct !{!9, !10, !11, !12, !13}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!"llvm.loop.unroll.disable"}
!12 = !{!"llvm.loop.isvectorized", i32 1}
!13 = !{!"llvm.loop.unroll.runtime.disable"}
!14 = distinct !{!14, !10, !11, !12}
!15 = distinct !{!15, !10, !11, !12, !13}
!16 = distinct !{!16, !10, !11, !12}
!17 = distinct !{!17, !10, !11, !12, !13}
!18 = distinct !{!18, !10, !11, !12}
