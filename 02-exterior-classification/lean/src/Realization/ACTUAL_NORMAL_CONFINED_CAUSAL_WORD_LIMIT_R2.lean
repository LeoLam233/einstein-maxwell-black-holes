import GEODESIC_ACTUAL_NORMAL_COMPARISON_R3

/-! The exact closed causal endpoint relation of real finite-piece
words confined in a normal chart. This does not invoke global
hyperbolicity or a pre-existing closed ambient causal relation. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def ActualChartConfinedCausalPiece (G:Cov2) (V:SpaceTimeModel→SpaceTimeModel)
    (U:Set SpaceTimeModel) (x y:SpaceTimeModel) : Prop :=
  ∃ c:ℝ→SpaceTimeModel,c 0=x ∧ c 1=y ∧ ChartCausalTrace G V U c 0 1

namespace ActualNormalBox
variable {G:Cov2} {O:Set SpaceTimeModel} {V:SpaceTimeModel→SpaceTimeModel}
  {z:SpaceTimeModel} {A:ActualChartIVP G O z} (B:ActualNormalBox A)

theorem confined_causal_word_inside
    (C:ChartCone G O V) {p x y:SpaceTimeModel} (hp:p∈Metric.ball z B.r)
    (R:Relation.ReflTransGen (ActualChartConfinedCausalPiece G V (Metric.ball z B.r)) x y)
    (start:ChartTimelike G V p (B.log p x)) :
    ChartTimelike G V p (B.log p y) := by
  induction R with
  | refl => exact start
  | @tail y w _ e ih =>
      obtain ⟨c,Q,Y,D⟩ := e
      have S : ChartTimelike G V p (B.log p (c 0)) := Q.symm ▸ ih
      have E := B.trace_inside C hp D S 1 (right_mem_Icc.mpr zero_le_one)
      rwa [Y] at E

theorem confined_causal_word_closed_cone
    (C:ChartCone G O V) {x y:SpaceTimeModel}
    (hx:x∈Metric.ball z B.r) (hy:y∈Metric.ball z B.r)
    (R:Relation.ReflTransGen (ActualChartConfinedCausalPiece G V (Metric.ball z B.r)) x y) :
    B.world x y≤0 ∧ chartB G x (B.log x y) (V x)≤0 := by
  obtain ⟨p,hp,hp0⟩ := B.earlier_centres C hx
  have hW := actual_pair_left B.world hp (B.world_continuous C.metric hx hy)
  have hV := actual_pair_left B.log hp (B.log_continuous hx hy)
  have hO : ∀ᶠ s in 𝓝[>] 0,p s∈O := hp0.mono (fun _ h=>B.point_mem h.1)
  have hT := C.pair_tendsto (B.point_mem hx) hp hO hV
  have h : ∀ᶠ s in 𝓝[>] 0,ChartTimelike G V (p s) (B.log (p s) y) :=
    hp0.mono (fun _ S=>B.confined_causal_word_inside C S.1 R S.2)
  exact ⟨le_of_tendsto hW (h.mono (fun _ H=>H.1.le)),
    le_of_tendsto hT (h.mono (fun _ H=>H.2.le))⟩

theorem confined_causal_word_limit_log
    (C:ChartCone G O V) {x y:SpaceTimeModel}
    (hx:x∈Metric.ball z B.r) (hy:y∈Metric.ball z B.r)
    {I:Type*} (l:Filter I) [l.NeBot] (p q:I→SpaceTimeModel)
    (P:Tendsto p l (𝓝 x)) (Q:Tendsto q l (𝓝 y))
    (R:∀ᶠ i in l,p i∈Metric.ball z B.r ∧ q i∈Metric.ball z B.r ∧
      Relation.ReflTransGen (ActualChartConfinedCausalPiece G V (Metric.ball z B.r)) (p i) (q i)) :
    x=y ∨ ChartCausal G V x (B.log x y) := by
  by_cases e:x=y
  · exact Or.inl e
  apply Or.inr
  have eV : B.log x y≠0 := by
    intro Z
    have h:=B.log_right hx hy
    have m:=B.log_domain hx hy
    rw [Z] at h m
    exact e ((A.exp_zero C.spray m).symm.trans h)
  have W := (B.world_continuous C.metric hx hy).tendsto.comp (P.prodMk_nhds Q)
  have L := (B.log_continuous hx hy).tendsto.comp (P.prodMk_nhds Q)
  have T := C.pair_tendsto (B.point_mem hx) P (R.mono (fun _ h=>B.point_mem h.1)) L
  have H := R.mono (fun _ S=>B.confined_causal_word_closed_cone C S.1 S.2.1 S.2.2)
  have w : B.world x y≤0 := le_of_tendsto W (H.mono (fun _ S=>S.1))
  have p0 : chartB G x (B.log x y) (V x)≤0 := le_of_tendsto T (H.mono (fun _ S=>S.2))
  exact ⟨w,lt_of_le_of_ne p0 (C.pair_ne_zero (B.point_mem hx) eV w (C.time _ (B.point_mem hx)))⟩

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.confined_causal_word_inside
#print axioms EMClassification.ActualNormalBox.confined_causal_word_closed_cone
#print axioms EMClassification.ActualNormalBox.confined_causal_word_limit_log
