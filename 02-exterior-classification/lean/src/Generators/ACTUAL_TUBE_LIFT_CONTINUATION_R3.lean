import TOD6_HORIZON_GENERATOR_COMPATIBLE_LIFTS_COMMON_INTERVAL_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_LIFT_PAST_TERMINAL
import TOD6_HORIZON_GENERATOR_FILL_FINITE_LIFT_ENDPOINT_R2

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- Continue the same lifted physical curve by local inverses to its true
endpoint, provided every finite partial lift has its limit inside the tube.
The tube is allowed to overlap itself; it need not be a covering map. -/
theorem horizon_generator_actual_tube_lift_continuation
    {Y M : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace M] [T2Space M]
    (Ψ : Y → M) (hΨ : Continuous Ψ)
    (hLocal : ∀ q : Y, ∃ e : OpenPartialHomeomorph Y M, q ∈ e.source ∧ EqOn e Ψ e.source)
    (γ : ℝ → M) (hγ : ContinuousOn γ (Icc (0:ℝ) 1))
    (p : Y) (hp : Ψ p = γ 0)
    (hLimit : ∀ t ∈ Ioc (0:ℝ) 1, ∀ f : ℝ → Y, ContinuousOn f (Ico 0 t) →
      f 0 = p → EqOn (Ψ ∘ f) γ (Ico 0 t) →
      ∃ q, Tendsto f (𝓝[Ico (0:ℝ) t] t) (𝓝 q)) :
    ∃ F : ℝ → Y, ContinuousOn F (Icc (0:ℝ) 1) ∧
      F 0 = p ∧ EqOn (Ψ ∘ F) γ (Icc (0:ℝ) 1) := by
  classical
  let T : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧
    ∃ f : ℝ → Y, ContinuousOn f (Icc 0 t) ∧ f 0 = p ∧ EqOn (Ψ ∘ f) γ (Icc 0 t)}
  obtain ⟨e,he,heq⟩ := hLocal p
  obtain ⟨a,ha,f,hf,hf₀,_,hm⟩ := horizon_generator_begin_actual_local_tube_lift Ψ e heq γ hγ p he hp
  have haT : a ∈ T := ⟨⟨ha.1.le,ha.2⟩,f,hf,hf₀,hm⟩
  have hNE : T.Nonempty := ⟨a,haT⟩
  have hBdd : BddAbove T := ⟨1,fun t ht => ht.1.2⟩
  let b := sSup T
  have hb : 0 < b := ha.1.trans_le (le_csSup hBdd haT)
  have hb' : b ≤ 1 := csSup_le hNE (fun t ht => ht.1.2)
  let W := fun (r : ℝ) => if h : r ∈ T then Classical.choose h.2 else fun _ => p
  have hW (r : ℝ) (hr : r ∈ T) :
      ContinuousOn (W r) (Icc 0 r) ∧ W r 0 = p ∧ EqOn (Ψ ∘ W r) γ (Icc 0 r) := by
    simpa only [W,dite_eq_left hr] using (Classical.choose_spec hr.2)
  have hSub (r s : ℝ) (hr : r ∈ T) (hs : s ∈ T) :
      EqOn (W r) (W s) (Icc 0 (min r s)) := by
    have hm₁ : Icc (0:ℝ) (min r s) ⊆ Icc 0 r := Icc_subset_Icc le_rfl (min_le_left _ _)
    have hm₂ : Icc (0:ℝ) (min r s) ⊆ Icc 0 s := Icc_subset_Icc le_rfl (min_le_right _ _)
    have hLI (y : Y) : ∃ U ∈ 𝓝 y, InjOn Ψ U := by
      obtain ⟨e',hy,he'⟩ := hLocal y
      refine ⟨e'.source,e'.open_source.mem_nhds hy,?_⟩
      intro u hu v hv h
      exact e'.injOn hu hv ((he' hu).trans (h.trans (he' hv).symm))
    exact horizon_generator_compatible_lifts_on_common_interval Ψ hLI γ (W r) (W s)
      (le_min hr.1.1 hs.1.1) ((hW r hr).1.mono hm₁) ((hW s hs).1.mono hm₂)
      ((hW r hr).2.2.mono hm₁) ((hW s hs).2.2.mono hm₂)
      ((hW r hr).2.1.trans (hW s hs).2.1.symm)
  have hCo (t : ℝ) (ht : t ∈ Ico (0:ℝ) b) : ∃ r ∈ T, t < r :=
    exists_lt_of_lt_csSup hNE ht.2
  obtain ⟨F,hF,hMap,hR⟩ := horizon_generator_glue_compatible_lifts Ψ γ p T W hCo
    (fun r hr => (hW r hr).1)
    (fun r hr t ht => (hW r hr).2.2 ht) (fun r hr s hs => hSub r s hr hs)
  have hF₀ : F 0 = p :=
    (hR a haT 0 ⟨⟨le_rfl,hb⟩,⟨le_rfl,ha.1.le⟩⟩).trans (hW a haT).2.1
  obtain ⟨q,hq⟩ := hLimit b ⟨hb,hb'⟩ F hF hF₀ (fun t ht => hMap t ht)
  obtain ⟨G,hG,hGF,hGb⟩ := horizon_generator_fill_finite_lift_endpoint F hb q hF hq
  have hG₀ : G 0 = p := (hGF ⟨le_rfl,hb⟩).trans hF₀
  have hGproj : EqOn (Ψ ∘ G) γ (Icc 0 b) := by
    intro t ht
    change Ψ (G t) = γ t
    rcases lt_or_eq_of_le ht.2 with hlt|he'
    · rw [hGF ⟨ht.1,hlt⟩]
      exact hMap t ⟨ht.1,hlt⟩
    · subst t
      rw [hGb]
      have hNear : (𝓝[Ico (0:ℝ) b] b).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ico hb.ne]
        exact ⟨hb.le,le_rfl⟩
      let _ : (𝓝[Ico (0:ℝ) b] b).NeBot := hNear
      have hγ' : Tendsto γ (𝓝[Ico (0:ℝ) b] b) (𝓝 (γ b)) := (hγ b ⟨hb.le,hb'⟩).mono (fun _ h => ⟨h.1,h.2.le.trans hb'⟩)
      have hProj := (hΨ.continuousAt.tendsto.comp hq)
      have hEv : Ψ ∘ F =ᶠ[𝓝[Ico (0:ℝ) b] b] γ :=
        mem_of_superset (self_mem_nhdsWithin : Ico (0:ℝ) b ∈ 𝓝[Ico (0:ℝ) b] b) (fun s hs => hMap s hs)
      exact tendsto_nhds_unique (hProj.congr' hEv) hγ'
  rcases lt_or_eq_of_le hb' with hlt|he'
  · obtain ⟨e',he',he'q⟩ := hLocal (G b)
    obtain ⟨r,hr,F',hF',hOld,hNew,_⟩ :=
      horizon_generator_actual_tube_lift_past_terminal Ψ e' he'q γ hγ G hb.le hlt hG hGproj he'
    have hrT : r ∈ T := ⟨⟨hb.le.trans hr.1.le,hr.2⟩,F',hF',
      (hOld (left_mem_Icc.mpr hb.le)).trans hG₀,hNew⟩
    exact False.elim (not_lt_of_ge (le_csSup hBdd hrT) hr.1)
  · rw [←he']
    exact ⟨G,hG,hG₀,hGproj⟩

end EMClassification
#print axioms EMClassification.horizon_generator_actual_tube_lift_continuation