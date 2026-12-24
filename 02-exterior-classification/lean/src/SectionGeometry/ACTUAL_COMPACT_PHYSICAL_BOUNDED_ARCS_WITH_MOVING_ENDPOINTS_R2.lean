import TOD4_S1_ACTUAL_SAME_BOUNDED_ARC_LIMIT_MOVING_ENDS_NONCOLLAPSE
import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATIONS_RESTORE_ACTUAL_HALF_LINE_R4

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1350000 in
/-- Compact bounded-duration physical arcs have a common uniform
observation limit and a genuine ambient continuous limit arc.
The moving terminal physical event is retained at the actual
limiting duration; it is positive for disjoint end bands. -/
theorem actualS1_bounded_original_compact_arcs_give_same_ambient_limit_with_both_end_events
    {M Y : Type*} [TopologicalSpace M] [MetricSpace Y]
    (K : Set M) (Kc : IsCompact K) (F : M→Y)
    (FE : Topology.IsClosedEmbedding (F∘Subtype.val : K→Y))
    (E₀ E₁ : Set M) (EC₀ : IsClosed E₀) (EC₁ : IsClosed E₁) (disj : Disjoint E₀ E₁)
    (R : ℝ) (R0 : 0≤R) (d : ℕ→ℝ) (dI : ∀ n,d n∈Icc (0:ℝ) R)
    (a : ∀ n,Icc (0:ℝ) (d n)→K) (C : NNReal)
    (L : ∀ n,LipschitzWith C ((F∘Subtype.val)∘a n))
    (U : ℕ→Set M) (Uc : ∀ j,IsClosed (U j))
    (inside : ∀ j,∀ᶠ n in atTop,∀ t,(a n t).val∈U j)
    (ends : ∀ n,(a n ⟨0,le_rfl,(dI n).1⟩).val∈E₀ ∧ (a n ⟨d n,(dI n).1,le_rfl⟩).val∈E₁) :
    let clampA := fun n s=>(a n (actualS1FiniteArcClockClamp (d n) (dI n).1 s)).val
    ∃ (b : ℝ→M) (φ : ℕ→ℕ) (l : ℝ),StrictMono φ ∧ Continuous b ∧
      l∈Icc (0:ℝ) R ∧ 0<l ∧ Tendsto (d∘φ) atTop (𝓝 l) ∧ b 0∈E₀ ∧ b l∈E₁ ∧
      (∀ s∈Icc (0:ℝ) R,b s∈K∩⋂ j,U j) ∧ LipschitzOnWith C (F∘b) (Icc 0 R) ∧
      ∀ ε>0,∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) R,dist (F (clampA (φ n) s)) (F (b s))<ε := by
  classical
  intro clampA
  let e : K→Y := F∘Subtype.val
  let X := Icc (0:ℝ) R
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have Ec : Continuous e := FE.isEmbedding.continuous
  obtain ⟨l,lX,ψ,ψm,lim⟩ := (isCompact_Icc : IsCompact X).isSeqCompact (x:=d) dI
  let A := fun n : ℕ=> e∘a n∘actualS1FiniteArcClockClamp (d n) (dI n).1
  have AL (n : ℕ) : LipschitzWith C (A n) := by
    have Q := (L n).comp (actualS1_finite_arc_clock_clamp_lipschitz (d n) (dI n).1)
    have E : ((e∘a n)∘actualS1FiniteArcClockClamp (d n) (dI n).1)=A n := by funext; rfl
    rw [E] at Q
    simpa only [mul_one] using Q
  have bound (n : ℕ) (s t : X) : dist (A (ψ n) s.val) (A (ψ n) t.val)≤(C:ℝ)*R := by
    have E : dist s.val t.val≤R := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith only [s.property.1,t.property.2],by linarith only [s.property.2,t.property.1]⟩
    exact ((AL (ψ n)).dist_le_mul s.val t.val).trans (mul_le_mul_of_nonneg_left E C.coe_nonneg)
  let f := fun n=>BoundedContinuousFunction.mkOfBound
    (⟨A (ψ n)∘Subtype.val,(AL (ψ n)).continuous.comp continuous_subtype_val⟩ : C(X,Y))
    ((C:ℝ)*R) (bound n)
  have FL (n : ℕ) : LipschitzWith C (f n : X→Y) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (AL (ψ n)).dist_le_mul s.val t.val
  have K' : IsCompact (range e) := isCompact_range Ec
  have fk (n : ℕ) (t : X) : f n t∈range e := mem_range_self _
  obtain ⟨v,ξ,ξm,vlim,vK,vL⟩ := actualS1_actual_short_arcs_compact_uniform_subsequence
    (range e) K' f C FL fk
  let φ := ψ∘ξ
  have Φ : StrictMono φ := ψm.comp ξm
  have Dlim : Tendsto (d∘φ) atTop (𝓝 l) := lim.comp ξm.tendsto_atTop
  let h : X→K := fun t=>Classical.choose (vK t)
  have E (t : X) : e (h t)=v t := Classical.choose_spec (vK t)
  have HC : Continuous h := FE.isEmbedding.isInducing.continuous_iff.mpr
    (v.continuous.congr (fun t=>(E t).symm))
  let clock := actualS1FiniteArcClockClamp R R0
  let b : ℝ→M := fun s=>(h (clock s)).val
  have bC : Continuous b := continuous_subtype_val.comp (HC.comp (actualS1_finite_arc_clock_clamp_lipschitz R R0).continuous)
  have align (s : ℝ) (S : s∈X) : e (h ⟨s,S⟩)=F (b s) := by
    change e (h ⟨s,S⟩)=e (h (clock s))
    rw [show clock s=⟨s,S⟩ from actualS1_finite_arc_clock_clamp_same_if_inside R R0 s S]
  have uni : ∀ ε>0,∀ᶠ n in atTop,∀ s∈X,dist (F (clampA (φ n) s)) (F (b s))<ε := by
    intro ε P
    filter_upwards [vlim.eventually (ball_mem_nhds v P)] with n A s S
    rw [←align s S,E]
    exact ((BoundedContinuousFunction.lipschitz_eval_const (⟨s,S⟩ : X)).dist_le_mul (f (ξ n)) v).trans_lt
      (by simpa only [NNReal.coe_one,one_mul,Function.comp_apply] using mem_ball.mp A)
  have clY (B : Set M) (BC : IsClosed B) : IsClosed (e '' {p : K | p.val∈B}) :=
    ((BC.preimage continuous_subtype_val).isCompact.image Ec).isClosed
  have dis : Disjoint (e '' {p : K | p.val∈E₀}) (e '' {p : K | p.val∈E₁}) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,X,eq⟩ ⟨y,Y,ee⟩
    have same := FE.isEmbedding.injective (eq.trans ee.symm)
    exact Set.disjoint_left.mp disj X (same.symm ▸ Y)
  have Lφ (n : ℕ) : LipschitzOnWith C ((F∘clampA (φ n))) X := by
    have en : F∘clampA (φ n)=A (φ n) := by funext; rfl
    rw [en]
    exact (AL (φ n)).lipschitzOnWith
  have Eφ : ∀ᶠ n in atTop,
      F (clampA (φ n) 0)∈e '' {p : K | p.val∈E₀} ∧
      F (clampA (φ n) (d (φ n)))∈e '' {p : K | p.val∈E₁} := by
    apply Eventually.of_forall
    intro n
    refine ⟨⟨a (φ n) ⟨0,le_rfl,(dI (φ n)).1⟩,(ends (φ n)).1,?_⟩,
      ⟨a (φ n) ⟨d (φ n),(dI (φ n)).1,le_rfl⟩,(ends (φ n)).2,?_⟩⟩
    · change F (a (φ n) _).val=F (a (φ n) (actualS1FiniteArcClockClamp _ _ _)).val
      rw [actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ ⟨le_rfl,(dI (φ n)).1⟩]
    · change F (a (φ n) _).val=F (a (φ n) (actualS1FiniteArcClockClamp _ _ _)).val
      rw [actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ ⟨(dI (φ n)).1,le_rfl⟩]
  obtain ⟨_,l0,e0,e1⟩ := actualS1_same_bounded_native_arc_limit_keeps_both_moving_endpoints
    _ _ (clY E₀ EC₀) (clY E₁ EC₁) dis R R0 (fun n=>F∘clampA (φ n)) (F∘b) C
    (d∘φ) l Dlim (fun n=>dI (φ n)) Lφ Eφ uni
  have inherit (s : ℝ) (B : Set M) (M : F (b s)∈e '' {p : K | p.val∈B}) : b s∈B := by
    obtain ⟨x,X,E⟩ := M
    have F₀ : e x=e (h (clock s)) := E
    change (h (clock s)).val∈B
    rw [←FE.isEmbedding.injective F₀]
    exact X
  refine ⟨b,φ,l,Φ,bC,lX,l0,Dlim,inherit 0 E₀ e0,inherit l E₁ e1,?_,?_,uni⟩
  · intro s S
    have Kb : b s∈K := (h (clock s)).property
    refine ⟨Kb,mem_iInter.mpr fun j=>?_⟩
    have P : Tendsto (fun n=>F (clampA (φ n) s)) atTop (𝓝 (F (b s))) :=
      Metric.tendsto_nhds.mpr fun ε P=>(uni ε P).mono fun _ N=>N s S
    apply inherit s (U j)
    exact (clY (U j) (Uc j)).mem_of_tendsto P
      ((Φ.tendsto_atTop.eventually (inside j)).mono fun n N=>⟨a (φ n) _,N _,rfl⟩)
  · apply LipschitzOnWith.of_dist_le_mul
    intro s S t T
    change dist (F (b s)) (F (b t))≤_
    rw [←align s S,←align t T,E,E]
    exact vL.dist_le_mul ⟨s,S⟩ ⟨t,T⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_bounded_original_compact_arcs_give_same_ambient_limit_with_both_end_events

