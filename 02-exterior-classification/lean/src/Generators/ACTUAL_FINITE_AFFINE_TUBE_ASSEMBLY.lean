import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_LIFT_CONTINUATION_R3
import TOD6_HORIZON_GENERATOR_FINITE_LIFT_TERMINAL_ALTERNATIVE

open Set Function Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {B M : Type*} [NormedAddCommGroup B] [CompleteSpace B]
  [TopologicalSpace M] [T2Space M]

def horizonGeneratorPositiveTube (B : Type*) [Norm B] (rb rr : ℝ) :
    Set (ℝ × (B × ℝ)) :=
  {p | ‖p.2.1‖ < rb ∧ p.2.2 ∈ Ioo 0 rr}

/-- The finite-affine branch exits at neither half-width wall, at no
zero-radius boundary point in the exterior, and at no point of the fixed
timelike line. The standing continuation check consumes the length clock
of each *actual* partial lift, rather than postulating a global lift. -/
theorem horizon_generator_actual_finite_affine_tube_contradiction
    (ϕ : ℝ × (B × ℝ) → M) (hϕ : Continuous ϕ)
    (γ : ℝ → M) (hγ : ContinuousOn γ (Icc (0:ℝ) 1))
    (rb rr : ℝ) (hb : 0 < rb) (hr : 0 < rr) (D : Set M)
    (hγD : MapsTo γ (Icc (0:ℝ) 1) D)
    (hSheet : ∀ q : ℝ × (B × ℝ), ‖q.2.1‖ < rb → q.2.2 = 0 → ϕ q ∉ D)
    (hSep : ∀ q ∈ horizonGeneratorPositiveTube B rb rr, ϕ q ≠ γ 1) :
    let Y := horizonGeneratorPositiveTube B rb rr
    let Ψ : Y → M := fun q => ϕ q.val
    (∀ q : Y, ∃ e : OpenPartialHomeomorph Y M, q ∈ e.source ∧ EqOn e Ψ e.source) →
    ∀ p : Y, Ψ p = γ 0 →
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ f : ℝ → Y, ContinuousOn f (Ico 0 t) →
      f 0 = p → EqOn (Ψ ∘ f) γ (Ico 0 t) →
      ∃ L : Ico (0:ℝ) t → ℝ, ∃ L₀ C : ℝ, 0 ≤ C ∧
        (let l : Filter (Ico (0:ℝ) t) := comap Subtype.val (𝓝[Ico (0:ℝ) t] t)
         Tendsto L l (𝓝 L₀) ∧
         (∀ s s', dist (f s.val).val (f s'.val).val ≤ C*|L s-L s'|) ∧
         (∀ᶠ s in l, ‖(f s.val).val.2.1‖ ≤ rb/2) ∧
         ∀ᶠ s in l, (f s.val).val.2.2 ∈ Icc 0 (rr/2))) →
    False := by
  dsimp only
  let Y := horizonGeneratorPositiveTube B rb rr
  let Ψ : Y → M := fun q => ϕ q.val
  intro hLocal p hp hBudget
  have hC : Continuous Ψ := hϕ.comp continuous_subtype_val
  suffices hTerminal : ∀ t ∈ Ioc (0:ℝ) 1, ∀ f : ℝ → Y, ContinuousOn f (Ico 0 t) →
      f 0 = p → EqOn (Ψ ∘ f) γ (Ico 0 t) →
      ∃ q, Tendsto f (𝓝[Ico (0:ℝ) t] t) (𝓝 q) by
    obtain ⟨F,_,_,hF⟩ := horizon_generator_actual_tube_lift_continuation Ψ hC hLocal γ hγ p hp hTerminal
    exact hSep (F 1).val (F 1).property (hF ⟨zero_le_one,le_rfl⟩)
  intro t ht f hf hf₀ hMap
  let X := Ico (0:ℝ) t
  let l : Filter X := comap Subtype.val (𝓝[X] t)
  have hU : map (Subtype.val : X → ℝ) l = 𝓝[X] t := by
    apply map_comap_of_mem
    rw [Subtype.range_coe]
    exact self_mem_nhdsWithin
  have hne : (𝓝[X] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    change t ∈ closure (Ico (0:ℝ) t)
    rw [closure_Ico ht.1.ne]
    exact ⟨ht.1.le,le_rfl⟩
  let _ : l.NeBot := by
    apply Filter.NeBot.of_map (m:=(Subtype.val : X → ℝ))
    rwa [hU]
  obtain ⟨L,L₀,C,hC',hL,hΔ,hbCap,hrCap⟩ := hBudget t ht f hf hf₀ hMap
  let lift : X → ℝ × (B × ℝ) := fun s => (f s.val).val
  have hγ' : Tendsto γ (𝓝[X] t) (𝓝 (γ t)) :=
    (hγ t ⟨ht.1.le,ht.2⟩).mono (fun _ h => ⟨h.1,h.2.le.trans ht.2⟩)
  have hγ'' : Tendsto (γ ∘ (Subtype.val : X → ℝ)) l (𝓝 (γ t)) := by
    change map (γ ∘ Subtype.val) l ≤ 𝓝 (γ t)
    rw [← map_map,hU]
    exact hγ'
  have hEq : ϕ ∘ lift = γ ∘ (Subtype.val : X → ℝ) := by
    funext s
    exact hMap s.property
  have hϕ' : Tendsto (ϕ ∘ lift) l (𝓝 (γ t)) := by rwa [hEq]
  obtain ⟨q,hq,he,hBq,hRq⟩ := horizon_generator_finite_lift_terminal_alternative
    lift L L₀ hL C hC' hΔ ϕ hϕ (γ t) hϕ' rb rr hb hr hbCap hrCap
  have hR' : q.2.2 ∈ Ioo 0 rr := hRq.resolve_left (fun h0 =>
    hSheet q hBq h0 (by rw [he]; exact hγD ⟨ht.1.le,ht.2⟩))
  let q' : Y := ⟨q,hBq,hR'⟩
  refine ⟨q',tendsto_subtype_rng.mpr ?_⟩
  change map ((Subtype.val : Y → ℝ × (B × ℝ)) ∘ f) (𝓝[X] t) ≤ 𝓝 q
  rw [←hU,Filter.map_map]
  exact hq

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_finite_affine_tube_contradiction