import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_LOCAL_EXTENSIONS
import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_GLUE_OPEN_PIECES_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

/-- A finite affine deadline is reached once each confined maximal
    left segment below that deadline can be continued in the same
    vector field on the same actual lifted slice. -/
theorem horizon_actual_slice_ode_reaches_finite_deadline_with_local_extensions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (S : Set E) (p : E) {a t₀ d : ℝ}
    (ha : a < t₀) (_hd : t₀ ≤ d)
    (hV : ∀ q ∈ S, ∃ U ∈ 𝓝 q, ∃ W : E → E, ContDiffAt ℝ 1 W q ∧ EqOn W V (S ∩ U))
    (hSeed : ∃ b > t₀, ∃ f : ℝ → E, f t₀ = p ∧ MapsTo f (Ioo a b) S ∧
      ∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t)
    (hContinue : ∀ b ∈ Ioc t₀ d, ∀ f : ℝ → E, f t₀ = p → MapsTo f (Ioo a b) S →
      (∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t) →
      ∃ c > b, ∃ g : ℝ → E, g t₀ = p ∧ MapsTo g (Ioo a c) S ∧
        ∀ t ∈ Ioo a c, HasDerivAt g (V (g t)) t) :
    ∃ b > d, ∃ f : ℝ → E, f t₀ = p ∧ MapsTo f (Ioo a b) S ∧
      ∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t := by
  classical
  let P (b : ℝ) (f : ℝ → E) := f t₀ = p ∧ MapsTo f (Ioo a b) S ∧
    ∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t
  let T := {b | t₀ < b ∧ ∃ f, P b f}
  by_contra h
  have hBd : BddAbove T := ⟨d,fun b hb => le_of_not_gt (fun hbd => h ⟨b,hbd,hb.2⟩)⟩
  obtain ⟨b,hb,f,hf⟩ := hSeed
  have hbT : b ∈ T := ⟨hb,f,hf⟩
  let B := sSup T
  have hN : T.Nonempty := ⟨b,hbT⟩
  have hB : B ∈ Ioc t₀ d := ⟨hb.trans_le (le_csSup hBd hbT),
    csSup_le hN (fun c hc => le_of_not_gt (fun hcd => h ⟨c,hcd,hc.2⟩))⟩
  let F (b : ℝ) := if hb : b ∈ T then Classical.choose hb.2 else 0
  have hF (b : ℝ) (hb : b ∈ T) : P b (F b) := by
    rw [show F b = Classical.choose hb.2 from by simp [F,hb]]
    exact Classical.choose_spec hb.2
  have hEq (b : ℝ) (hb : b ∈ T) (c : ℝ) (hc : c ∈ T) :
      EqOn (F b) (F c) (Ioo a b ∩ Ioo a c) := by
    have he : t₀ ∈ Ioo a b ∩ Ioo a c := ⟨⟨ha,hb.1⟩,⟨ha,hc.1⟩⟩
    exact horizon_actual_slice_ode_unique_with_local_extensions V S (isOpen_Ioo.inter isOpen_Ioo)
      ((convex_Ioo a b).inter (convex_Ioo a c)).isPreconnected (F b) (F c)
      (fun t ht => (hF b hb).2.2 t ht.1) (fun t ht => (hF c hc).2.2 t ht.2)
      (fun _ ht => (hF b hb).2.1 ht.1) (fun _ ht => (hF c hc).2.1 ht.2) hV he ((hF b hb).1.trans (hF c hc).1.symm)
  obtain ⟨g,hg,hgD,hgEq⟩ := horizon_actual_slice_ode_glue_open_time_pieces V S T
    (fun t ht => exists_lt_of_lt_csSup hN ht.2) F
    (fun c hc => (hF c hc).2.1) (fun c hc => (hF c hc).2.2) hEq
  have hg₀ : g t₀ = p := (hgEq b hbT ⟨⟨ha,hB.1⟩,⟨ha,hb⟩⟩).trans (hF b hbT).1
  obtain ⟨c,hc,w,hw⟩ := hContinue B hB g hg₀ hg hgD
  have hcT : c ∈ T := ⟨hB.1.trans hc,w,hw⟩
  exact (not_lt_of_ge (le_csSup hBd hcT)) hc

end EMClassification
#print axioms EMClassification.horizon_actual_slice_ode_reaches_finite_deadline_with_local_extensions