import C30RTod5ThePhysicalSignedProductAndItsActualFourOriginColumnsPayTheOpenDiagonalClockPriceInItsOwnAngularChartR10
import C30RTod5TheActualReciprocalAngularGaugeKeepsTheEntireSignedInverseAndTheLocallyFixedMaterialScreenIsOrthogonalR4
import C30RSeatEndsTheTwoGenuineNormalColumnsOfTheOnePhysicalDoubleExponentialAndTheTrueAngularDerivativeAreItsEntireIntrinsicFirstJetAtEachAngularOriginR2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- At the actual overlap sector we use the original signed normal exponential
with the very same observer scale and measured material tag. All transfer to the
globally counted writer is on its genuine positive wedge, not on a label completion. -/
theorem c30rTod5_the_actual_registered_middle_of_the_same_partial_material_tube_supplies_its_original_signed_normal_clock_aperture
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    [ChartedSpace Ω ↥c.val][IsManifold I₂ ∞ ↥c.val]
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)
    (tag:↥c.val→H.originalPhysicalSeparatedDoubleSurface)
    (W:Set ↥c.val)(wo:IsOpen W)(wu:∀y∈W,y.val∈U)
    (same:∀y:↥c.val,∀hy:y.val∈U,tag y=b ⟨y.val,hy⟩ ∧ MaterialRoomAt tag y ∧
      witnessedPhysicalAngularReader (fun z:↥c.val=>(tag z).val.point) y)
    (obs:∀y∈W,SameOriginalMaterialObserverLegReading H B h (tag y))
    (T a κ:ℝ)(gt:1<a)(kp:0<κ)
    (fixed:∀z:U,z.val∈c.val→let m:=b z;let p:=m.val.point
        H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
          H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
          H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u)
    (f G:Ω×↥c.val→M)(w:↥c.val→ℝ)(ws:ContMDiff I₂ RModel ∞ w)
    (ge:G=(fun z:Ω×↥c.val=>f (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)))
    (x:↥c.val)(wx:x∈W)
    (fm:∀ᶠ z:Ω×↥c.val in 𝓝 (0,x),0<z.1.1→0<z.1.2→
      f z=partialMaterialMiddleFlight R c U b B h z)
    (t ρ:M→ℝ)
    (read:∀ᶠ z:Ω×↥c.val in 𝓝 (0,x),0<z.1.1→0<z.1.2→
      t (G z)=(Real.log z.1.1-Real.log z.1.2)/(2*κ) ∧ ρ (G z)=Real.sqrt (z.1.1*z.1.2)):
    ∃ O:Set ↥c.val,IsOpen O ∧ x∈O ∧ ∃ v>0,∃ m>0,∃ D>0,
      ∀y∈O,∀r∈Ioo (0:ℝ) v,C30RTod5ActualMixedDiagonalPrice H t ρ m D (G ((r,r),y)) := by
  classical
  let C:=↥c.val
  let z₀:Ω×C:=(0,x)
  let Z:Ω×C→Ω×C:=fun z=>(trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)
  let q:C→M:=fun y=>(tag y).val.point
  let k:C→SpaceTimeModel:=fun y=>Real.exp (-w y) • (B (tag y)).gaugedOutgoing (h (tag y))
  let n:C→SpaceTimeModel:=fun y=>Real.exp (w y) • (B (tag y)).gaugedIncoming (h (tag y))
  let Y:Ω×C→M:=fun z=>H.actualExpBase (q z.2,z.1.1 • k z.2+z.1.2 • n z.2)
  let A:=partialMaterialMiddleFlight R c U b B h
  have zc:Continuous Z:=by
    have cw:Continuous (fun z:Ω×C=>Real.exp (-w z.2)):=Real.continuous_exp.comp (ws.continuous.comp continuous_snd).neg
    have one:Continuous (fun z:Ω×C=>Real.exp (-w z.2)*z.1.1):=
      cw.mul (continuous_fst.comp continuous_fst)
    have two:Continuous (fun z:Ω×C=>z.1.2/Real.exp (-w z.2)):=
      (continuous_snd.comp continuous_fst).div cw (fun _=>Real.exp_ne_zero _)
    exact (one.prodMk two).prodMk continuous_snd
  have zzero:Z z₀=z₀:=by simp [Z,z₀,trueNormalFibreMove]
  have close:Tendsto Z (𝓝 z₀) (𝓝 z₀):=by
    have h:=zc.tendsto z₀
    rw [zzero] at h
    exact h
  have localMiddle:∀ᶠ z:Ω×C in 𝓝 z₀,z.2∈W:=
    continuous_snd.continuousAt.preimage_mem_nhds (wo.mem_nhds wx)
  have origin:Y=ᶠ[𝓝 z₀]A∘Z:=by
    filter_upwards [localMiddle] with z hz
    have u:=wu z.2 hz
    have eq:= (same z.2 u).1
    change Y z=partialMaterialMiddleFlight R c U b B h (Z z)
    change Y z=(if v:z.2.val∈U then
      H.actualExpBase ((b ⟨z.2.val,v⟩).val.point,(Real.exp (-w z.2)*z.1.1) •
        (B (b ⟨z.2.val,v⟩)).gaugedOutgoing (h (b ⟨z.2.val,v⟩))+
        (z.1.2/Real.exp (-w z.2)) • (B (b ⟨z.2.val,v⟩)).gaugedIncoming (h (b ⟨z.2.val,v⟩)))
      else z.2.val.val.point)
    rw [dif_pos u,←eq]
    congr 1
    simp only [Y,q,k,n,smul_smul,div_eq_mul_inv,←Real.exp_neg,neg_neg]
    rw [mul_comm (z.1.1) (Real.exp (-w z.2))]
  have signed:=the_original_physical_middle_event_writer_of_the_same_marked_partial_component_is_smooth_in_both_directions_on_a_true_open_four_dimensional_neighbourhood_of_the_mark
     R c U b B h tag W wo wu same obs x wx
  have regular:=c30rTod5_the_real_smooth_reciprocal_angular_gauge_puts_the_same_signed_material_writer_in_its_own_balanced_normal_product A w ws x signed
  have room:∀ᶠ z:Ω×C in 𝓝 z₀,∃K:OpenPartialHomeomorph (Ω×C) M,
     z∈K.source ∧ Y=ᶠ[𝓝 z]K ∧ ContMDiffAt L STModel ∞ Y z ∧ ContMDiffAt STModel L ∞ K.symm (Y z):=by
    filter_upwards [regular,eventually_eventually_nhds.mpr origin] with z hz e
    obtain ⟨K,src,fj,fs,ks⟩:=hz
    have ey:Y=ᶠ[𝓝 z]A∘Z:=e
    have atz:Y z=(A∘Z) z:=ey.self_of_nhds
    exact ⟨K,src,ey.trans fj,fs.congr_of_eventuallyEq ey,atz.symm ▸ ks⟩
  have positive:∀ᶠ z:Ω×C in 𝓝 z₀,0<z.1.1→0<z.1.2→Y z=G z:=by
    filter_upwards [origin,close.eventually fm] with z yz hz a b
    have e:0<(Z z).1.1∧0<(Z z).1.2:=
      ⟨mul_pos (Real.exp_pos _) a,div_pos b (Real.exp_pos _)⟩
    exact yz.trans ((hz e.1 e.2).symm.trans (congrFun ge z).symm)
  have reads:∀ᶠ z:Ω×C in 𝓝 z₀,0<z.1.1→0<z.1.2→
      t (Y z)=(Real.log z.1.1-Real.log z.1.2)/(2*κ) ∧ ρ (Y z)=Real.sqrt (z.1.1*z.1.2) :=by
    filter_upwards [positive,read] with z eq rd a b
    rw [eq a b]
    exact rd a b
  obtain ⟨K,ks,kr,ys,ki⟩:=room.self_of_nhds
  obtain ⟨y0,jet⟩:=the_one_intrinsic_first_jet_of_the_true_signed_physical_exponential_at_zero_is_its_two_unchanged_native_normal_legs_and_its_original_angular_tangent H q k n x ys
  obtain ⟨kk,nn,kn,fut,past⟩:=both_reciprocally_balanced_original_normal_legs_at_the_same_genuine_double_mark_have_their_true_null_squares_physical_future_and_past_signs_and_exact_half_pairing (B (tag x)) (h (tag x)) (w x) (hp _)
  have fiz:(H.flow.eval T∘q)=ᶠ[𝓝 x]q:=by
    filter_upwards [wo.mem_nhds wx] with y hy
    have u:=wu y hy
    have eq:tag y=b ⟨y.val,u⟩:=(same y u).1
    change H.flow.eval T ((tag y).val.point)=(tag y).val.point
    rw [eq]
    exact congrArg (fun p:H.originalPhysicalSeparatedDoubleSurface=>p.val.point) (fixed ⟨y.val,u⟩ y.property).1
  let ret (m:H.originalPhysicalSeparatedDoubleSurface):Prop:=
    (let k₀:SpaceTimeModel:=(B m).gaugedOutgoing (h m)
     H.framePush T m.val.point k₀=a • k₀) ∧
    (let n₀:SpaceTimeModel:=(B m).gaugedIncoming (h m)
     H.framePush T m.val.point n₀=a⁻¹ • n₀)
  have eq:tag x=b ⟨x.val,wu x wx⟩:=(same x (wu x wx)).1
  have marks:ret (tag x):=by
    rw [eq]
    exact (fixed ⟨x.val,wu x wx⟩ x.property).2 _ (hp _)
  let D:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush T (q x)
  let k₀:SpaceTimeModel:=(B (tag x)).gaugedOutgoing (h (tag x))
  let n₀:SpaceTimeModel:=(B (tag x)).gaugedIncoming (h (tag x))
  have fk:D k₀=a • k₀:=marks.1
  have fn:D n₀=a⁻¹ • n₀:=marks.2
  have fk':H.framePush T (q x) (k x)=a • k x:=by
    change D (Real.exp (-w x) • k₀)=a • Real.exp (-w x) • k₀
    rw [map_smul,fk,smul_comm]
  have fn':H.framePush T (q x) (n x)=a⁻¹ • n x:=by
    change D (Real.exp (w x) • n₀)=a⁻¹ • Real.exp (w x) • n₀
    rw [map_smul,fn,smul_comm]
  have qs:MDifferentiableAt I₂ STModel q x:=((same x (wu x wx)).2.2.1).mdifferentiableAt (by simp)
  let Dq:Ω→L[ℝ]SpaceTimeModel:=mfderiv I₂ STModel q x
  have orth:=c30rTod5_the_original_return_fixing_the_material_angular_germ_makes_its_same_two_physical_nonunit_eigenlegs_orthogonal_to_that_screen H q x T a (k x) (n x) qs fiz gt fk' fn'
  have cert:
      H.g (Y z₀) (k x) (k x)=0 ∧ H.g (Y z₀) (n x) (n x)=0 ∧
      0<H.g (Y z₀) (k x) (n x) ∧ FutureCausal H.g H.timeDirection (Y z₀) (k x) ∧
      FutureCausal H.g H.timeDirection (Y z₀) (-(n x)) ∧
      (∀v:Ω,H.g (Y z₀) (Dq v) (k x)=0 ∧ H.g (Y z₀) (Dq v) (n x)=0):=by
    have jan:Y z₀=q x:=y0
    rw [jan]
    exact ⟨kk,nn,kn.symm ▸ (by norm_num : (0:ℝ)<1/2),fut,past,orth⟩
  obtain ⟨O,oo,xo,v,vp,m,mp,D,Dp,out⟩:=
     c30rTod5_an_actual_bismooth_signed_normal_product_supplies_true_balanced_diagonal_clock_prices_on_an_open_angular_neighbourhood
       H Y x t ρ κ kp room reads (k x) (n x) Dq jet cert.1 cert.2.1 cert.2.2.1
       cert.2.2.2.1 cert.2.2.2.2.1 cert.2.2.2.2.2
  let diag:ℝ×C→Ω×C:=fun z=>((z.1,z.1),z.2)
  have dg:Tendsto diag (𝓝 (0,x)) (𝓝 z₀):=
    ((continuous_fst.prodMk continuous_fst).prodMk continuous_snd).tendsto (0,x)
  obtain ⟨V,Q,Vo,zero,Qo,xx,inc⟩:=mem_nhds_prod_iff'.mp (dg.eventually positive)
  obtain ⟨s,sp,sv⟩:=Metric.mem_nhds_iff.mp (Vo.mem_nhds zero)
  refine ⟨O∩Q,oo.inter Qo,⟨xo,xx⟩,min v s,lt_min vp sp,m,mp,D,Dp,?_⟩
  intro y hy r hr
  have both:=lt_min_iff.mp hr.2
  have rb:r∈Metric.ball (0:ℝ) s:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1]; exact both.2
  have e:Y ((r,r),y)=G ((r,r),y):=inc (show (r,y)∈V×ˢQ from ⟨sv rb,hy.2⟩) hr.1 hr.1
  exact e ▸ out y hy.1 r ⟨hr.1,both.1⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_actual_registered_middle_of_the_same_partial_material_tube_supplies_its_original_signed_normal_clock_aperture
