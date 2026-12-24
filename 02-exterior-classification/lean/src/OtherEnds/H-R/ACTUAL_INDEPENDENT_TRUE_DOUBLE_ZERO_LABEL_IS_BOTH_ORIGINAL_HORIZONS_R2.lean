import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_CORNER_NOT_ONE_ACTIVE_GERM
import TOD6_OTHER_END_ACTUAL_SAME_LABEL_EQUIVALENT_SIGNED_TESTS
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- A retained genuine boundary label with two independent signed zeros
is a true corner of both original horizons. One cannot certify corner
status by the mere equality of two invented defining functions. -/
theorem OriginalKIDEndContext.other_end_actual_independent_cut_double_zero_is_both_original_horizons
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      ∀ A : Set M, l.germ = 𝓝[A] (Q.selectedEnd.ι x) →
      ∀ f g : SpaceModel → ℝ,
      (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ A ↔ 0 < f y ∧ 0 < g y) →
      f x = 0 → g x = 0 → DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      ∀ u w : SpaceModel, fderiv ℝ f x u=1 → fderiv ℝ g x u=0 → fderiv ℝ g x w=1 →
      l.point ∈ Q.raw.HplusClosed ∧ l.point ∈ Q.raw.HminusClosed := by
  obtain ⟨R,hR,hOne⟩ := Q.other_end_actual_ordinary_own_positive_scale_and_native_hessian
  refine ⟨R,hR,?_⟩
  intro x hx l he ho A hGerm f g hSign hf0 hg0 hf hg u w hu hu' hw
  have hNot (h : (l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
      (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed)) : False := by
    obtain ⟨a,v,κ,_,ha0,ha,hκ,_,hv,hRow,hA,_⟩ := hOne x hx l he h
    obtain ⟨_,_,_,hOut,_,_⟩ := Q.raw.other_end_actual_ordinary_original_exterior_persists_on_closed_window l h
    have hFilters : 𝓝[A] (Q.selectedEnd.ι x) = 𝓝[Q.raw.outside] (Q.selectedEnd.ι x) :=
      hGerm.symm.trans (hOut.trans (congrArg (fun p => 𝓝[Q.raw.outside] p) he))
    have hj : ContinuousAt Q.selectedEnd.ι x :=
      (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hR.trans_lt hx))).continuousAt
    have heq := hj.tendsto.eventually (nhdsWithin_eq_iff_eventuallyEqSet.mp hFilters)
    have ha' : fderiv ℝ a x (κ⁻¹ • v) = 1 := by
      rw [map_smul,hRow,hv,mul_one]; simp [smul_eq_mul,hκ.ne']
    apply other_end_actual_corner_germ_not_same_as_one_active f g a x u w (κ⁻¹ • v)
      hf hg (ha.differentiableAt (by simp)) hf0 hg0 ha0 hu hu' hw ha'
    filter_upwards [hA,heq,hSign] with y h₁ h₂ h₃
    exact h₁.symm.trans ((Iff.of_eq h₂.symm).trans h₃)
  rcases Q.raw.other_end_actual_original_marked_boundary_has_ordinary_or_corner l ho with h|h|h
  · exact (hNot (Or.inl h)).elim
  · exact (hNot (Or.inr h)).elim
  · exact h

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_independent_cut_double_zero_is_both_original_horizons
