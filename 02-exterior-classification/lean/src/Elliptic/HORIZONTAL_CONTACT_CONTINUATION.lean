import TOD4_CONTACT_COERCIVITY_NEIGHBORHOOD_R2

/-! The actual contact alternative prevents loss of q>0 along any
continuous branch on a compact parameter interval once the end
bounds cover its complement. The outside-compact positivity and
local supersolution alternative remain geometric/PDE inputs. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem contactParameter_open_closed_from_same_family
    {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X] [PreconnectedSpace P]
    (q : P → X → ℝ) (K : Set X) (hK : IsCompact K) (hne : K.Nonempty)
    (hJoint : ∀ p, ∀ x ∈ K, ContinuousAt (Function.uncurry q) (p,x))
    (hSeparate : ∀ x, Continuous (fun p => q p x))
    (hEnds : ∀ p x, x ∉ K → 0 < q p x)
    (hContact : ∀ p, (∀ x, 0 ≤ q p x) →
      (∀ x, 0 < q p x) ∨ (∀ x, q p x=0))
    (hAnchor : ∀ p, ∃ x, 0 < q p x)
    (p₀ : P) (hStart : ∀ x, 0 < q p₀ x) :
    ∀ p x, 0 < q p x := by
  let S : Set P := {p | ∀ x, 0 < q p x}
  let C : Set P := ⋂ x, {p : P | 0 ≤ q p x}
  have hS : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    intro p hp
    obtain ⟨e,he,c,hc,hLower⟩ := positiveOnCompact_uniform_near q p K hK hne
      (hJoint p) (fun x _ => hp x)
    refine ⟨e,he,?_⟩
    intro r hr x
    by_cases hx : x∈K
    · exact hc.trans_le (hLower r (Metric.mem_ball.mp hr) x hx)
    · exact hEnds r x hx
  have hC : IsClosed C := isClosed_iInter (fun x => isClosed_le continuous_const (hSeparate x))
  have hEq : S=C := by
    ext p
    constructor
    · intro hp
      exact mem_iInter.mpr fun x => (hp x).le
    · intro hp
      have hNon (x : X) : 0≤q p x := mem_iInter.mp hp x
      rcases hContact p hNon with h | h
      · exact h
      · obtain ⟨x,hx⟩ := hAnchor p
        rw [h x] at hx
        exact (lt_irrefl _ hx).elim
  have hSc : IsClosed S := hEq.symm ▸ hC
  have hAll : S=univ := (show IsClopen S from ⟨hSc,hS⟩).eq_univ ⟨p₀,hStart⟩
  intro p x
  have hp : p∈S := by rw [hAll]; exact mem_univ _
  exact hp x

theorem contact_asymptotic_parameter_positive
    (a s : ℝ) (hs : 0 < s) (hA : a^2=1-s^2):
    ((1+s)/s)^2-(a/s)^2 = 2*(1+s)/s ∧ 0 < ((1+s)/s)^2-(a/s)^2 := by
  have h : ((1+s)/s)^2-(a/s)^2 = 2*(1+s)/s := by
    field_simp
    linarith only [hA]
  exact ⟨h,by rw [h]; positivity⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactParameter_open_closed_from_same_family
#print axioms EMClassification.Tod4.contact_asymptotic_parameter_positive