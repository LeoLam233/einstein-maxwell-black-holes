import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import INPUT_FOUNDATION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*}

def horizon_actual_stationary_flow_reverse (φ : StationaryFlow M) : StationaryFlow M where
  eval t := φ.eval (-t)
  zero x := by rw [neg_zero,φ.zero]
  add s t x := by rw [neg_add,φ.add]

theorem horizon_saturation_reverse (φ : StationaryFlow M) (E : Set M) :
    saturation (horizon_actual_stationary_flow_reverse φ) E = saturation φ E := by
  ext x
  constructor
  · rintro ⟨t,y,hy,h⟩
    exact ⟨-t,y,hy,h⟩
  · rintro ⟨t,y,hy,h⟩
    exact ⟨-t,y,hy,by simpa [horizon_actual_stationary_flow_reverse] using h⟩

variable [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem horizon_DInfinity_reverse (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) (ι : SpaceModel → M) (R : ℝ) :
    DInfinity g (fun x => -V x) (horizon_actual_stationary_flow_reverse φ) ι R =
      DInfinity g V φ ι R := by
  unfold DInfinity DOC
  rw [horizon_saturation_reverse]
  ext p
  constructor
  · rintro ⟨⟨x,hx,hpx⟩,⟨y,hy,hyp⟩⟩
    exact ⟨⟨y,hy,(actualChronological_reverse_iff g V p y).mp hyp⟩,
      ⟨x,hx,(actualChronological_reverse_iff g V x p).mp hpx⟩⟩
  · rintro ⟨⟨x,hx,hpx⟩,⟨y,hy,hyp⟩⟩
    exact ⟨⟨y,hy,(actualChronological_reverse_iff g V y p).mpr hyp⟩,
      ⟨x,hx,(actualChronological_reverse_iff g V p x).mpr hpx⟩⟩

theorem horizon_actual_causal_piece_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {p q : M} (h : CausalPiece g V p q) :
    CausalPiece g (fun x => -V x) q p := by
  obtain ⟨c,h0,h1,hcont,hfuture⟩ := h
  let α := positiveAffineCut 1 0
  have hval (s : ℝ) : α s = 1-s := by
    dsimp [α,positiveAffineCut]
    ring
  have hα : Continuous α := continuous_const.add (continuous_const.mul continuous_id)
  have hC : MapsTo α (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    change 0 ≤ α t ∧ α t ≤ 1
    rw [hval]
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hα0 : α 0=1 := by rw [hval,sub_zero]
  have hα1 : α 1=0 := by rw [hval,sub_self]
  refine ⟨c ∘ α,(congrArg c hα0).trans h1,(congrArg c hα1).trans h0,
    hcont.comp hα.continuousOn hC,?_⟩
  intro t ht
  have hI : α t ∈ Ioo (0 : ℝ) 1 := by
    change 0 < α t ∧ α t < 1
    rw [hval]
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  obtain ⟨hc,hg⟩ := hfuture (α t) hI
  have hd : HasDerivAt α (-1) t := by
    have hh : HasDerivAt α (((0:ℝ)-1)*1) t :=
      ((hasDerivAt_id t).const_mul ((0:ℝ)-1)).const_add 1
    rw [show (((0:ℝ)-1)*1) = -1 by norm_num] at hh
    exact hh
  refine ⟨hc.comp t hd.differentiableAt.mdifferentiableAt,?_⟩
  rw [actualReverseVelocity c t hc]
  simpa only [FutureCausal,Function.comp_apply,map_neg,neg_apply,neg_neg] using hg

theorem horizon_actual_causal_piece_in_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {D : Set M} {p q : D} (h : CausalPieceIn g V D p q) :
    CausalPieceIn g (fun x => -V x) D q p := by
  obtain ⟨c,h0,h1,hMap,hcont,hfuture⟩ := h
  let α := positiveAffineCut 1 0
  have hval (s : ℝ) : α s = 1-s := by
    dsimp [α,positiveAffineCut]
    ring
  have hα : Continuous α := continuous_const.add (continuous_const.mul continuous_id)
  have hC : MapsTo α (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    change 0 ≤ α t ∧ α t ≤ 1
    rw [hval]
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hα0 : α 0=1 := by rw [hval,sub_zero]
  have hα1 : α 1=0 := by rw [hval,sub_self]
  refine ⟨c ∘ α,(congrArg c hα0).trans h1,(congrArg c hα1).trans h0,
    hMap.comp hC,hcont.comp hα.continuousOn hC,?_⟩
  intro t ht
  have hI : α t ∈ Ioo (0 : ℝ) 1 := by
    change 0 < α t ∧ α t < 1
    rw [hval]
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  obtain ⟨hc,hg⟩ := hfuture (α t) hI
  have hd : HasDerivAt α (-1) t := by
    have hh : HasDerivAt α (((0:ℝ)-1)*1) t :=
      ((hasDerivAt_id t).const_mul ((0:ℝ)-1)).const_add 1
    rw [show (((0:ℝ)-1)*1) = -1 by norm_num] at hh
    exact hh
  refine ⟨hc.comp t hd.differentiableAt.mdifferentiableAt,?_⟩
  rw [actualReverseVelocity c t hc]
  simpa only [FutureCausal,Function.comp_apply,map_neg,neg_apply,neg_neg] using hg

theorem horizon_actual_causalReach_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {p q : M} (h : CausalReach g V p q) : CausalReach g (fun x => -V x) q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (horizon_actual_causal_piece_reverse g V h)).trans ih

theorem horizon_actual_causalIn_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {D : Set M} {p q : D} (h : CausalIn g V D p q) : CausalIn g (fun x => -V x) D q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (horizon_actual_causal_piece_in_reverse g V h)).trans ih

theorem horizon_actual_causalIn_reverse_iff (g : MetricField M) (V : (x : M) → TVec x)
    {D : Set M} (p q : D) : CausalIn g (fun x => -V x) D q p ↔ CausalIn g V D p q := by
  constructor
  · intro h
    simpa only [neg_neg] using horizon_actual_causalIn_reverse g (fun x => -V x) h
  · exact horizon_actual_causalIn_reverse g V

theorem horizon_actual_GH_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {D : Set M} (h : GlobalHyperbolicityOn g V D) : GlobalHyperbolicityOn g (fun x => -V x) D := by
  refine ⟨?_,?_⟩
  · intro p U hU hp
    obtain ⟨N,hN,hpN,hNU,hConv⟩ := h.1 p U hU hp
    refine ⟨N,hN,hpN,hNU,?_⟩
    intro a ha b hb x hax hxb
    exact hConv b hb a ha x ((horizon_actual_causalIn_reverse_iff g V b x).mp hxb)
      ((horizon_actual_causalIn_reverse_iff g V x a).mp hax)
  · intro p q
    simpa only [horizon_actual_causalIn_reverse_iff,and_comm] using h.2 q p

end
end EMClassification
#print axioms EMClassification.horizon_DInfinity_reverse
#print axioms EMClassification.horizon_actual_causalReach_reverse
#print axioms EMClassification.horizon_actual_GH_reverse
