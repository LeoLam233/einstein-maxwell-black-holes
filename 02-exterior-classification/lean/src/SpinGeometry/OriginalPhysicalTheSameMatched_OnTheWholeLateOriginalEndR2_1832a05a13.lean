import C30RTod5TheBareOriginalExteriorOwnsItsActualGlobalTemporalProductAndBothFieldsInTheVerySameFourPhysicalRimPacketsR8

/-! The original ADM Cartesian and polar readers are chosen once.
After matching the global stationary clock, the same Cartesian reader
on a later complete annulus still writes the very same physical events
at time zero, now in the matched product. No second harmonic chart or
shifted log radius is chosen. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 RestHarmonic ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

private theorem the_same_raw_ADM_chart_parameters_write_the_same_original_spacetime_event
    (H : ClassificationInput (M:=M) (S:=S)) (a b : ℝ) (ap : 0<a) (bp : 0<b)
    (v w : SpaceModel) (f g : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (ab : a=b) (vw : v=w) (fg : f=g) :
    restMassActualOriginalHarmonicTailPoint H a ap v f x=restMassActualOriginalHarmonicTailPoint H b bp w g x := by
  subst b w g
  rfl

theorem actual_the_same_matched_original_clock_keeps_its_harmonic_ADM_writer_as_the_true_zero_section_on_an_entire_late_round_annulus
    {I : Type*} (adm N : RestActualOriginalPhysicalEndReceipt H τ)
    (T : M→ℝ) (C : ActualGraphNativeLogClockCollars Q (Option I))
    (outer : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (k : OpenPartialHomeomorph Q SpaceModel) (B a : ℝ)
    (native : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k outer B)
    (os : (C.room none:Set Q)=outer.source) (od : C.depth none=fun q=>(outer q).1)
    (rad : ∀q∈outer.source,(outer q).1=Real.log ‖k q‖)
    (read : ∀p : H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (time : ∀p : H.actualOutsideOpen,H.actualOrbitProjection p∈C.above none a→
      T=ᶠ[𝓝 p.val]c30rTod5OriginalADMAffineClock adm)
    (sa : N.a=adm.a) (sm : N.m=adm.m) (sinv : ∀z,N.A.inverseChart z=adm.A.inverseChart z) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    ∃ (r : ℝ) (e : OpenPartialHomeomorph Q SpaceModel),
      N.productRadius≤r ∧ B<r ∧
      e.source={q | q∈k.source ∧ r<‖k q‖} ∧
      e.target={y | r<‖y‖} ∧
      (e : Q→SpaceModel)=(k : Q→SpaceModel) ∧
      (e.symm : SpaceModel→Q)=(k.symm : SpaceModel→Q) ∧
      ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∀y∈e.target,
        e.symm y∈outer.source ∧ (outer (e.symm y)).1=Real.log ‖y‖ ∧
        T (N.product (0,e.symm y)).val=0 ∧
        (N.product (0,e.symm y)).val=
          restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y) := by
  classical
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  obtain ⟨r₀,rB,_,_,kt,es,kf,ki,cut⟩ := native
  let r := max (max r₀ N.productRadius) (max B (Real.exp a))+1
  have mx : max (max r₀ N.productRadius) (max B (Real.exp a))<r := lt_add_one _
  have r₁ : r₀<r := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt mx
  have r₂ : N.productRadius≤r := ((le_max_right _ _).trans (le_max_left _ _)).trans mx.le
  have r₃ : B<r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt mx
  have r₄ : Real.exp a<r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt mx
  let V : Set SpaceModel := {y|r<‖y‖}
  have Vo : IsOpen V := isOpen_lt continuous_const continuous_norm
  let e := (k.symm.restrOpen V Vo).symm
  have et : e.target={y|r<‖y‖} := by
    ext y
    change (y∈k.target ∧ r<‖y‖) ↔ r<‖y‖
    rw [kt]
    exact ⟨And.right,fun h=>⟨r₁.trans h,h⟩⟩
  refine ⟨r,e,r₂,r₃,rfl,et,rfl,rfl,?_,?_,?_⟩
  · exact kf.mono (fun _ h=>h.1)
  · exact ki.mono (fun _ h=>h.1)
  intro y hy
  have yr : r<‖y‖ := by
    rw [et] at hy
    exact hy
  have yk : y∈k.target := by
    rw [kt]
    exact r₁.trans yr
  let q := k.symm y
  have qk : q∈k.source := k.map_target yk
  have qread : k q=y := k.right_inv yk
  have ov : q∈outer.source := by
    rw [es]
    exact ⟨qk,qread.symm ▸ (r₃.trans yr)⟩
  have l : (outer q).1=Real.log ‖y‖ := by rw [rad q ov,qread]
  have depth : a<(outer q).1 := by
    rw [l,←Real.log_exp a]
    exact Real.log_lt_log (Real.exp_pos _) (r₄.trans yr)
  let p := adm.product (0,q)
  have qp : H.actualOrbitProjection p=q := adm.orbit 0 q
  have late : H.actualOrbitProjection p∈C.above none a := by
    change H.actualOrbitProjection p∈(C.room none:Set Q) ∧ a<C.depth none (H.actualOrbitProjection p)
    rw [qp,os,od]
    exact ⟨ov,depth⟩
  have zero : T p.val=0 :=
    (time p late).self_of_nhds.trans ((c30rTod5_the_actual_original_ADM_product_clock_is_affine_and_zero_on_its_own_chosen_cut adm).1 q)
  have np : N.product.symm p=(0,q) := (read p).trans (Prod.ext zero qp)
  have xeq : N.product (0,q)=p := by rw [←np,N.product.apply_symm_apply]
  refine ⟨ov,l,?_,?_⟩
  · change T (N.product (0,q)).val=0
    rw [xeq]
    exact zero
  · change (N.product (0,q)).val=_
    rw [xeq]
    exact (cut y yk).trans
      (the_same_raw_ADM_chart_parameters_write_the_same_original_spacetime_event H
        adm.a N.a adm.a0 N.a0 adm.m N.m adm.A.inverseChart N.A.inverseChart (restTimeWrittenSlice τ y)
        sa.symm sm.symm (funext sinv).symm)

#print axioms actual_the_same_matched_original_clock_keeps_its_harmonic_ADM_writer_as_the_true_zero_section_on_an_entire_late_round_annulus
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
