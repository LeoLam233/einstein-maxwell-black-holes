import C30RSeat03SharpNativePoint
import C30RSeat03JointBarrier
open Set Filter Function Matrix Metric
open scoped BigOperators Topology ContDiff Matrix
namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section

def C30RCutBoundsOnNativeFibre (G:C30RCornerCoord→R4)(O:Set C30RCornerCoord)
    (κ L p:ℝ)(χ:ℝ→ℝ)(y:ℝ×ℝ)(z:SpaceTimeModel)(e m:ℝ):Prop:=
  let R := (c30rCornerRegEvent κ y.1 y.2 ⁻¹' O) ∩ (c30rCornerRegEvent κ y.1 y.2 ⁻¹' (c30rCornerAngularFoot ⁻¹' O))
  let M := c30rCornerRatioCut G κ y.1 y.2 χ
  let g:Cov2:=fun x=>M (e,e^p,x)
  (e,e^p,z)∈c30rCornerCutRoom M L p R ∧ (e,-e^p,z)∈c30rCornerCutRoom M L p R ∧
  chartVectorDivergence g (stationaryGraphNormalCoord g (c30rCornerNativeSlope L p (e^p))) z ≤ -m*e^p ∧
  m*e^p≤chartVectorDivergence g (stationaryGraphNormalCoord g (c30rCornerNativeSlope L p (-(e^p)))) z

/-- A *single* cut threshold and margin over all deformation times, including
s=0, the continuum of physical angular centers, and the true cutoff annulus.
Compared with a parameter-by-parameter barrier this removes the unbounded
choice of radii as s approaches a limit. -/
theorem c30r_the_Ernst_rank_one_family_has_one_actual_both_signed_barrier_price_for_all_s_zero_through_one
    (G:C30RCornerCoord→R4)(K:C30RCornerCoord→V4)(f u v t:C30RCornerCoord→ℝ)
    (O:Set C30RCornerCoord)(oo:IsOpen O)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)(ks:∀i,ContDiffOn ℝ ∞ (fun x=>K x i) O)
    (fs:ContDiffOn ℝ ∞ f O)(us:ContDiffOn ℝ ∞ u O)(bs:ContDiffOn ℝ ∞ v O)(ts:ContDiffOn ℝ ∞ t O)
    (sy:∀x∈O,(G x).transpose=G x)
    (Y:Set (ℝ×ℝ))(yc:IsCompact Y)(foot:∀ y∈Y,(![0,0,y.1,y.2]:C30RCornerCoord)∈O)
    (lip:∀ y∈Y,let b:C30RCornerCoord:=![0,0,y.1,y.2]
      ∃ C>0,∃ h:Matrix (Fin 2) (Fin 2) ℝ,∃ w:Fin 2→ℝ,
        h.transpose=h ∧ 0<h 0 0 ∧ 0<h.det ∧ G b=c30rRindlerCov C 1 1 h ∧
        f b=sharpNorm (G b) (c30rScreenKilling w) ∧ K b=G b *ᵥ (c30rScreenKilling w)) :
    let P:=c30rNativeEndSharp G K f u v t
    let O':=c30rNativeEndSharpRoom O G K f u v t
    ∀ κ L p:ℝ,0<κ→0<L→0<p→p<1→∀ χ:ℝ→ℝ,ContDiff ℝ ∞ χ→
      ∀ Z:Set SpaceTimeModel,IsCompact Z→(∀z∈Z,z 1∈Icc (1/2:ℝ) 2)→
      ∃η>0,∃m>0,∀s∈Icc (0:ℝ) 1,∀e:ℝ,0<e→e<η→∀y∈Y,∀z∈Z,
        C30RCutBoundsOnNativeFibre (P s) (c30rJointSlice O' s) κ L p χ y z e m:=by
  intro P O' κ L p k lo pa p1 χ cs Z cz band
  let W:=Icc (0:ℝ) 1 ×ˢ Y
  have cw:IsCompact W:=isCompact_Icc.prod yc
  obtain ⟨op,reg⟩:=c30r_native_covariant_field_and_true_Killing_square_jointly_generate_the_open_smooth_family O oo G K f u v t gs ks fs us bs ts
  have S (w:C30RJointDomain)(hw:w∈O'):(P w.1 w.2).transpose=P w.1 w.2:=by
    ext i j
    have x:G w.2 j i=G w.2 i j:=congrArg (fun Q:R4=>Q i j) (sy w.2 hw.1)
    change _*(G w.2 j i-_*(_*_))=_*(G w.2 i j-_*(_*_))
    rw [x];ring
  have geom (q:C30RJointCenter)(hq:q∈W):
      (q.1,(![0,0,q.2.1,q.2.2]:C30RCornerCoord))∈O' ∧
      ∃C>0,∃h:Matrix (Fin 2) (Fin 2) ℝ,0<h.det ∧ P q.1 ![0,0,q.2.1,q.2.2]=c30rRindlerCov C 1 1 h:=by
    let b:C30RCornerCoord:=![0,0,q.2.1,q.2.2]
    obtain ⟨C,c,h,w,sy,h0,hd,g,fk,ki⟩:=lip q.2 hq.2
    obtain ⟨q1,d,ac,hd',det,trace⟩:=c30r_native_sharp_from_its_two_actual_foot_columns_derives_closed_interval_corner_trace_and_both_denominators
      G K f u v t q.1 b C h w c sy h0 hd g fk ki hq.1.1 hq.1.2
    exact ⟨⟨foot _ hq.2,by linarith only [hq.1.1],zero_lt_one.trans_le q1,(by norm_num:(0:ℝ)<1/4).trans_le d⟩,_,ac,_,hd',trace⟩
  obtain ⟨η,a,m,b,price⟩:=c30r_one_end_barrier_price_on_every_parameter_and_physical_angle_of_one_compact_family P κ L p χ cs O' op reg S W cw
    (fun q h=>(geom q h).1) (fun q h=>(geom q h).2) k lo pa p1 Z cz band
  exact ⟨η,a,m,b,fun s hs e ep sm y hy z hz=>price e ep sm (s,y) ⟨hs,hy⟩ z hz⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_the_Ernst_rank_one_family_has_one_actual_both_signed_barrier_price_for_all_s_zero_through_one
