import TOD2_REALIZATION_ACTUAL_NORMAL_PHYSICAL_CAUSAL_LOCAL_CLOSED_R4
import CAUSAL_ACTUAL_ARRIVAL_LABEL_SUBDIVISION_R2

/-! Closure of the actual finite-piece causal relation in compact,
uniformly clock-controlled families. Only finitely many time samples
need compact extraction. Local limits use true normal geodesics, not
a weakened Lipschitz definition of causal reach. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M]

def ActualCausalLimitRoom (g:MetricField M) (V:(x:M)→TVec x) (D N:Set M) (sub:N⊆D) : Prop :=
  ∀ x y:N,∀ f k:ℕ→N,Tendsto f atTop (𝓝 x)→Tendsto k atTop (𝓝 y)→
    (∀ᶠ i in atTop,CausalIn g V N (f i) (k i))→
    CausalIn g V D ⟨x.val,sub x.property⟩ ⟨y.val,sub y.property⟩

theorem actual_causal_limit_room_on_eventual_ambient_endpoints
    (g:MetricField M) (V:(x:M)→TVec x) (D N:Set M) (sub:N⊆D)
    (room:ActualCausalLimitRoom g V D N sub)
    (x y:D) (X:x.val∈N) (Y:y.val∈N) (p q:ℕ→D)
    (P:Tendsto p atTop (𝓝 x)) (Q:Tendsto q atTop (𝓝 y))
    (H:∀ᶠ i in atTop,∃ Pn:(p i).val∈N,∃ Qn:(q i).val∈N,
      CausalIn g V N ⟨(p i).val,Pn⟩ ⟨(q i).val,Qn⟩) : CausalIn g V D x y := by
  let xN:N:=⟨x.val,X⟩
  let yN:N:=⟨y.val,Y⟩
  classical
  let f (i:ℕ) : N:=if E:(p i).val∈N then ⟨(p i).val,E⟩ else xN
  let k (i:ℕ) : N:=if E:(q i).val∈N then ⟨(q i).val,E⟩ else yN
  have F : Tendsto f atTop (𝓝 xN) := by
    apply tendsto_subtype_rng.2
    apply (continuous_subtype_val.continuousAt.tendsto.comp P).congr'
    filter_upwards [H] with i hi
    simp only [Function.comp_apply,f,dite_eq_left hi.choose]
  have K : Tendsto k atTop (𝓝 yN) := by
    apply tendsto_subtype_rng.2
    apply (continuous_subtype_val.continuousAt.tendsto.comp Q).congr'
    filter_upwards [H] with i hi
    simp only [Function.comp_apply,k,dite_eq_left hi.choose_spec.choose]
  have J : ∀ᶠ i in atTop,CausalIn g V N (f i) (k i) := by
    filter_upwards [H] with i hi
    obtain ⟨Pi,Qi,h⟩:=hi
    simpa only [f,k,dite_eq_left Pi,dite_eq_left Qi] using h
  exact room xN yN f k F K J

abbrev ActualClockUnitInterval := Icc (0:ℝ) 1

def ActualClockedCausalPath (g:MetricField M) (V:(x:M)→TVec x) (D:Set M)
    (f:ActualClockUnitInterval→D) : Prop :=
  ∀ (a b:ActualClockUnitInterval) (h:a.val≤b.val) (N:Set M)
      (H:∀t:ActualClockUnitInterval,t.val∈Icc a.val b.val→(f t).val∈N),
      CausalIn g V N ⟨(f a).val,H a ⟨le_rfl,h⟩⟩
        ⟨(f b).val,H b ⟨h,le_rfl⟩⟩

end
end EMClassification
#print axioms EMClassification.actual_causal_limit_room_on_eventual_ambient_endpoints
