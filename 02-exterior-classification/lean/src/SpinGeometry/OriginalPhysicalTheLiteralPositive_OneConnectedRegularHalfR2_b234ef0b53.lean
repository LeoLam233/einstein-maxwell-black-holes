import C30RSeatSpin.OriginalPhysicalTheActualFiniteCrossingAndItsLiteralPositiveGaussChartsAreCompatibleThroughOnePhysicalSectionR2
import C30RSeatSpin.OriginalPhysicalTheSameFiniteRegularCutoffHasItsExactTrueReflectionAndMeasuredSeamWithoutChoosingAnotherRadius

/-! The actual positive Gauss chart is the restriction of this very
signed regular room to the true positive physical copy. Its target is
not an unrelated open subset: near every zero of the same cutoff's
original normal column, it is precisely the connected positive half
of every sufficiently small centred regular ball, with that centre
in its closure. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford SpinObstruction
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

theorem the_same_literal_positive_quotient_chart_has_the_connected_original_regular_half_and_approaches_its_true_zero_cut
    {X Q I : Type*} [TopologicalSpace X] [TopologicalSpace Q] [ChartedSpace SpaceModel X]
    {U : Set X} [Nonempty U] (D : ActualPhysicalSphericalSeamNormalCover X I U)
    (i : I) (E : U≃ₜ Q) (K : OpenPartialHomeomorph X SpaceModel)
    (z : SpaceModel) (zero : z 0=0) (c : ℝ) (cp : 0<c)
    (W : Set SpaceModel) (wo : IsOpen W) (wz : z∈W) (win : W⊆K.target)
    (written : ∀y∈W,K.symm y∈D.O i ∧ D.t i (K.symm y)=c*y 0) :
    let k := actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U D.originalOpen E K
    k.target=K.target∩K.symm ⁻¹' U ∧
    (∀y∈W,y∈k.target↔0<y 0) ∧
    ∃ r > 0, Metric.ball z r ⊆ W ∧
      ∀ s : ℝ, 0 < s → s ≤ r →
        let V := Metric.ball z s
        let P := V∩k.target
        P=(V∩{y:SpaceModel|0<y 0}) ∧ IsPreconnected P ∧ z∈closure P ∧ P.Nonempty := by
  intro k
  let inc := ActualSpatialMetricAtlas.restrictOpenInclusion U D.originalOpen
  have it : inc.target=U := ActualSpatialMetricAtlas.restrictOpenInclusion_target U D.originalOpen
  have tar : k.target=K.target∩K.symm ⁻¹' U := by
    change ((E.symm.toOpenPartialHomeomorph.trans inc).trans K).target=_
    rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.trans_target]
    rw [Homeomorph.toOpenPartialHomeomorph_target,preimage_univ,inter_univ,it]
  have side (y : SpaceModel) (hy : y∈W) : y∈k.target↔0<y 0 := by
    obtain ⟨ho,read⟩ := written y hy
    rw [tar]
    change (y∈K.target ∧ K.symm y∈U)↔0<y 0
    rw [and_iff_right (win hy),D.sign i _ ho,read]
    constructor
    · intro h
      by_contra! no
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos cp.le no)) h
    · exact mul_pos cp
  obtain ⟨r,rp,rin⟩ := Metric.isOpen_iff.mp wo z wz
  refine ⟨tar,side,r,rp,rin,?_⟩
  intro s sp small V P
  have vv : V⊆W := fun y hy=>rin (Metric.ball_subset_ball small hy)
  have zV : z∈V := Metric.mem_ball_self sp
  have Ve : IsOpen V := Metric.isOpen_ball
  let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) 0
  have lr (y : SpaceModel) : L y=y 0 := rfl
  let H := {y:SpaceModel|0<L y}
  have equal : P=V∩H := by
    ext y
    change (y∈V ∧ y∈k.target)↔(y∈V ∧ 0<L y)
    rw [lr]
    exact ⟨fun h=>⟨h.1,(side y (vv h.1)).mp h.2⟩,
      fun h=>⟨h.1,(side y (vv h.1)).mpr h.2⟩⟩
  have Pe : P=(V∩{y:SpaceModel|0<y 0}) := equal
  have hc : Convex ℝ H := by
    intro x hx y hy a b ha hb tot
    change 0<L (a • x+b • y)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hx₀ : 0<L x := hx
    have hy₀ : 0<L y := hy
    by_cases az : a=0
    · have bp : 0<b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx₀.le) (mul_pos bp hy₀)
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm az)) hx₀)
        (mul_nonneg hb hy₀.le)
  have Pc : IsPreconnected P := by
    rw [equal]
    exact ((convex_ball z s).inter hc).isPreconnected
  let v : SpaceModel := WithLp.toLp 2 (fun _ : Ix3=>(1:ℝ))
  have lone : L v=1 := rfl
  have lzero : L z=0 := (lr z).trans zero
  let f (t : ℝ) : SpaceModel := z+t • v
  have f0 : f 0=z := by simp [f]
  have fc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have cls : z∈closure P := by
    apply mem_closure_iff_nhds.mpr
    intro O₀ wo₀
    have both : O₀∩V ∈ 𝓝 z := inter_mem wo₀ (Ve.mem_nhds zV)
    have ee : ∀ᶠ t in 𝓝 (0:ℝ), f t∈O₀∩V :=
      fc.continuousAt.tendsto.eventually (f0.symm ▸ both)
    obtain ⟨η,ηp,ηin⟩ := Metric.mem_nhds_iff.mp ee
    have mid : η/2∈Metric.ball (0:ℝ) η := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
      linarith
    obtain ⟨ww,rv⟩ := ηin mid
    refine ⟨f (η/2),ww,?_⟩
    rw [equal]
    refine ⟨rv,?_⟩
    change 0<L (z+(η/2) • v)
    rw [map_add,lzero,map_smul,lone,zero_add,smul_eq_mul,mul_one]
    linarith
  obtain ⟨y,_,yp⟩ := mem_closure_iff_nhds.mp cls V (Ve.mem_nhds zV)
  exact ⟨Pe,Pc,cls,⟨y,yp⟩⟩

#print axioms the_same_literal_positive_quotient_chart_has_the_connected_original_regular_half_and_approaches_its_true_zero_cut
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
