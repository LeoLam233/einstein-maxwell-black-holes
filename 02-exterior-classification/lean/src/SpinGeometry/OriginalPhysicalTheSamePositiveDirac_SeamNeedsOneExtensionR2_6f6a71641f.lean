import integration_tod3.SpinActualTheSameLocalPhysicalMaxwellRepresentativesBuildAFiniteFixedInwardRoomFamilyOverTheTrueCompactSeamBand

/-! The whole inward Dirac band does not require separate field rooms at
its positive points. Its actual restricted chart provides both physical
vectors and the original threshold there. Only true seam points need an
extension, and only their actual signed normal row is used. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem the_already_present_positive_chart_builds_its_own_inward_seed_using_the_same_two_original_divergence_fields
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (ts : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (t∘Subtype.val)) (p : U) :
    Nonempty (ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val) := by
  let C := A.restrictOpen U Uo
  let W := (C.chart p).target
  let T₀ := fun y=>t ((C.chart p).symm y).val
  let ep := fun y=>(E.vector p y).ofLp
  let zp := fun y=>(Z.vector p y).ofLp
  refine ⟨{ W := W, openW := (C.chart p).open_target
            center := ?_, target := ?_, t₀ := T₀, E₀ := ep, Z₀ := zp
            tSmooth := ts p, eSmooth := ?_, zSmooth := ?_, samePhysical := ?_ }⟩
  · rw [←A.restrictOpenChart_apply U Uo p p]
    exact (C.chart p).map_source (C.memSource p)
  · intro x hx
    have h : x∈A.halfWrittenTarget U p.val := A.restrictOpenChart_target U Uo p ▸ hx
    exact h.1
  · intro i
    exact (PiLp.proj 2 (fun _ : Ix3=>ℝ) i).contDiff.comp_contDiffOn (E.smooth p)
  · intro i
    exact (PiLp.proj 2 (fun _ : Ix3=>ℝ) i).contDiff.comp_contDiffOn (Z.smooth p)
  · intro q y hy F hp hw
    let x := (C.chart q).symm y
    have hq : x∈(C.chart q).source := (C.chart q).map_target hy
    have xq : (C.chart q) x=y := (C.chart q).right_inv hy
    have xA : x.val=(A.chart q.val).symm y := A.restrictOpenChart_inv_apply U Uo q y hy
    have xqs : x.val∈(A.chart q.val).source := A.restrictOpenChart_mem_ambient U Uo q x hq
    have xp : x.val∈(A.chart p.val).source := xA.symm ▸ hp
    have xpC : x∈(C.chart p).source := by
      change x∈(A.restrictOpenChart U Uo p).source
      rw [A.restrictOpenChart_source U Uo p]
      exact xp
    have yA : A.chart q.val x.val=y := (A.restrictOpenChart_apply U Uo q x).symm.trans xq
    have xpRead : C.chart p x=F y :=
      (A.restrictOpenChart_apply U Uo p x).trans (congrArg (A.chart p.val) xA)
    have td : C.transition q p=ᶠ[𝓝 y] F := A.restrictOpen_transition_germ U Uo q p y hy
    let L := actualSpatialJacobian F y
    have gram : C.metric q y=L.transpose*C.metric p (F y)*L := by
      have g := A.metricTransition q.val p.val x.val ⟨xqs,xp⟩
      rw [yA] at g
      exact g
    have ju : IsUnit L.det := by
      apply isUnit_iff_ne_zero.mpr
      intro zero
      have d := congrArg Matrix.det gram
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,zero,zero_mul,zero_mul] at d
      exact (C.metricPositive q y hy).ne' d
    have pay (V : RestActualSpatialDivergenceField C) :
        actualNativeSpatialVectorPull F (fun z=>(V.vector p z).ofLp) y=
          (V.vector q y).ofLp := by
      have v := V.changes q p x ⟨hq,xpC⟩
      rw [xq,xpRead,td.fderiv_eq] at v
      have z := actual_spatial_transfer_vector (fderiv ℝ F y) (V.vector q y)
      rw [v] at z
      change L⁻¹ *ᵥ (V.vector p (F y)).ofLp=(V.vector q y).ofLp
      have eq : L *ᵥ (V.vector q y).ofLp=(V.vector p (F y)).ofLp := z
      rw [←eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ju,Matrix.one_mulVec]
    refine ⟨?_,pay E,pay Z⟩
    change t ((C.chart p).symm (F y)).val=t x.val
    rw [←xpRead,(C.chart p).left_inv xpC]

theorem the_complete_original_inward_band_only_requires_the_physical_seed_at_its_true_seam_points
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t s : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (ts : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (t∘Subtype.val)) (K : Set M)
    (seam : ∀p : K,p.val∉U→
      ∃seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val,
        t p.val=0 ∧ seed.t₀ (A.chart p.val p.val)=t p.val ∧
          (fderiv ℝ (s∘(A.chart p.val).symm) (A.chart p.val p.val))
            (WithLp.toLp 2 (seed.Z₀ (A.chart p.val p.val)))=0) :
    ∀p : K,∃seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val,
      p.val∉U→t p.val=0 ∧ seed.t₀ (A.chart p.val p.val)=t p.val ∧
        (fderiv ℝ (s∘(A.chart p.val).symm) (A.chart p.val p.val))
          (WithLp.toLp 2 (seed.Z₀ (A.chart p.val p.val)))=0 := by
  intro p
  by_cases h : p.val∈U
  · obtain ⟨seed⟩ := the_already_present_positive_chart_builds_its_own_inward_seed_using_the_same_two_original_divergence_fields
      U Uo t E Z ts ⟨p.val,h⟩
    exact ⟨seed,fun hn=>(hn h).elim⟩
  · obtain ⟨seed,eq⟩ := seam p h
    exact ⟨seed,fun _=>eq⟩

#print axioms the_already_present_positive_chart_builds_its_own_inward_seed_using_the_same_two_original_divergence_fields
#print axioms the_complete_original_inward_band_only_requires_the_physical_seed_at_its_true_seam_points
end
end EMClassification.Tod3.SwitchedFlux
