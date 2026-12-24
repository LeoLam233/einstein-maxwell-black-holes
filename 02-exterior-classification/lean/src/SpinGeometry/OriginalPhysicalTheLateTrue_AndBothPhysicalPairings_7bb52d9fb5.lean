
import integration_tod3.SpinActualOneOriginalCompactSphericalCutProducesTheEntireSmoothProperHeightWithTheUnshiftedTailClocks
import integration_tod3.SpinActualMarkedDiracVariableScalar
import integration_tod3.RestActualSpatialDivergencePairing

/-! A price for the raw original logarithmic cylinder is a price for the
actual Dirac exhaustion. Deep slabs agree as sets. At each late point
both the depth and the proper global cut-height agree as germs with the
same original logarithm, so the physical fields are never relabelled. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 SpinClifford SpinEnd RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {Q I : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q] [Fintype I]

theorem the_same_late_physical_dirac_height_has_the_actual_cylindrical_slabs_and_both_original_derivatives_at_every_deep_point
    (A : ActualSpatialMetricAtlas Q) (F : ActualC30RMarkedSpinLift A)
    (D : ActualSpinEndHeightCover Q I) (i : I) (U : Set Q) (d : Q→ℝ)
    (b R : ℝ) (bn : 0≤b) (bR : b+2<R)
    (tail : D.tail i={q | q∈U ∧ b<d q})
    (profile : ∀q∈D.tail i,D.depth i q=actualSpinNativeSmoothCutHeightProfile b (d q)) :
    (∀s≥R,{q | q∈D.tail i ∧ D.depth i q∈Icc s (s+1)}=
      {q | q∈U ∧ d q∈Icc s (s+1)}) ∧
    ∀q∈D.tail i,R≤D.depth i q →
      q∈U ∧ D.depth i q=d q ∧
      D.depth i=ᶠ[𝓝 q]d ∧ D.height=ᶠ[𝓝 q]d ∧
      F.nativeScalarGradient q (D.depth i ∘ (A.chart q).symm) (A.chart q q)=
        F.nativeScalarGradient q (d ∘ (A.chart q).symm) (A.chart q q) ∧
      ∀ W : RestActualSpatialDivergenceField A,W.pairing D.height q=W.pairing d q := by
  have upper {q : Q} (hq : q∈D.tail i) : D.depth i q≤d q := by
    rw [profile q hq]
    unfold actualSpinNativeSmoothCutHeightProfile
    have E : b*Real.smoothTransition (d q-b-1)≤b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (d q-b-1)) bn
    linarith
  have raw {q : Q} (hq : q∈D.tail i) (deep : b+2≤d q) : D.depth i q=d q := by
    rw [profile q hq,(actual_spin_native_cut_height_profile_is_smooth_and_keeps_both_its_original_cut_and_unshifted_tail b).2.2 _ deep]
  constructor
  · intro s sR
    ext q
    constructor
    · rintro ⟨hq,h⟩
      have L : b+2≤d q := bR.le.trans (sR.trans (h.1.trans (upper hq)))
      have hu := hq
      rw [tail] at hu
      rw [raw hq L] at h
      exact ⟨hu.1,h⟩
    · rintro ⟨hq,h⟩
      have L : b+2≤d q := bR.le.trans (sR.trans h.1)
      have T : q∈D.tail i := by
        rw [tail]
        exact ⟨hq,(lt_add_of_pos_right b (by norm_num : 0<(2:ℝ))).trans_le L⟩
      exact ⟨T,(raw T L).symm ▸ h⟩
  · intro q hq hR
    have hd : b+2<D.depth i q := bR.trans_le hR
    have qU := hq
    rw [tail] at qU
    have N : ∀ᶠ x in 𝓝 q,x∈D.tail i := (D.tailOpen i).mem_nhds hq
    have near : ∀ᶠ x in 𝓝 q,b+2<D.depth i x :=
      ((D.depthSmooth i).continuousOn.continuousAt ((D.tailOpen i).mem_nhds hq)) (Ioi_mem_nhds hd)
    have one : D.depth i=ᶠ[𝓝 q]d := (N.and near).mono (fun x hx=>raw hx.1 (hx.2.le.trans (upper hx.1)))
    have two : D.height=ᶠ[𝓝 q]d := (N.and near).mono (fun x hx=>by
      have h₂ : 2≤D.depth i x := by linarith only [bn,hx.2]
      rw [D.height_on_end i hx.1,actual_spin_depth_profile_far _ h₂]
      exact raw hx.1 (hx.2.le.trans (upper hx.1)))
    let c := A.chart q
    let y := c q
    have qs : q∈c.source := A.memSource q
    have nearQ : Tendsto c.symm (𝓝 y) (𝓝 q) := by
      simpa only [c.left_inv qs] using
        (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source qs))).tendsto
    have C₁ : (D.depth i ∘ c.symm)=ᶠ[𝓝 y](d ∘ c.symm) := nearQ.eventually one
    have C₂ : (D.height ∘ c.symm)=ᶠ[𝓝 y](d ∘ c.symm) := nearQ.eventually two
    refine ⟨qU.1,one.eq_of_nhds,one,two,?_,?_⟩
    · unfold ActualC30RMarkedSpinLift.nativeScalarGradient
      rw [C₁.fderiv_eq]
    · intro W
      unfold RestActualSpatialDivergenceField.pairing
      rw [C₂.fderiv_eq]
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_same_late_physical_dirac_height_has_the_actual_cylindrical_slabs_and_both_original_derivatives_at_every_deep_point
