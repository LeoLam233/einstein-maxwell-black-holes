import TOD2_REALIZATION_ACTUAL_ABSOLUTE_CLOCK_CAUSAL_WORD_JOIN_R3
import TOD2_REALIZATION_ACTUAL_NORMAL_ROOM_LIFT_AND_CLOCKED_WORD_R6

namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
variable {g:MetricField M} {V:(x:M)→TVec x} {D:Set M} {T:D→ℝ} {K:ℝ} {x y:D}
namespace ActualNativeClockedCausalWord

def normalizedClock (W:ActualNativeClockedCausalWord g V D T K x y)
    (s:ActualClockUnitInterval) : Icc (T x) (T y) :=
  ⟨T x+(T y-T x)*s.val,
    by linarith only [mul_nonneg (sub_nonneg.mpr W.order) s.property.1],
    by linarith only [mul_le_mul_of_nonneg_left s.property.2 (sub_nonneg.mpr W.order)]⟩

def normalizedPath (W:ActualNativeClockedCausalWord g V D T K x y)
    (s:ActualClockUnitInterval) : D :=
  W.path (W.normalizedClock s)

omit [IsManifold STModel 1 M] in
theorem normalized_endpoints (W:ActualNativeClockedCausalWord g V D T K x y) :
    W.normalizedPath ⟨0,le_rfl,zero_le_one⟩=x ∧ W.normalizedPath ⟨1,zero_le_one,le_rfl⟩=y := by
  have E0 : W.normalizedClock ⟨0,le_rfl,zero_le_one⟩=⟨T x,le_rfl,W.order⟩ :=
    Subtype.ext (by change T x+(T y-T x)*0=T x;ring)
  have E1 : W.normalizedClock ⟨1,zero_le_one,le_rfl⟩=⟨T y,W.order,le_rfl⟩ :=
    Subtype.ext (by change T x+(T y-T x)*1=T y;ring)
  unfold normalizedPath
  rw [E0,E1]
  exact ⟨W.start,W.stop⟩

omit [IsManifold STModel 1 M] in
theorem normalized_clocked_causality_and_price
    (W:ActualNativeClockedCausalWord g V D T K x y) :
    ActualClockedCausalPath g V D W.normalizedPath ∧
    ∀s t:ActualClockUnitInterval,dist (W.normalizedPath s) (W.normalizedPath t)≤(K*(T y-T x))*dist s t := by
  let Δ:=T y-T x
  let u:=W.normalizedClock
  let f:=W.normalizedPath
  have Δ0 : 0≤Δ := sub_nonneg.mpr W.order
  have mon (s t:ActualClockUnitInterval) (st:s≤t) : (u s).val≤(u t).val := by
    have U := mul_le_mul_of_nonneg_left (show s.val≤t.val from st) Δ0
    change T x+Δ*s.val≤T x+Δ*t.val
    linarith only [U]
  refine ⟨?_,?_⟩
  · intro a b ab N H
    by_cases e:Δ=0
    · have U : u a=u b := by apply Subtype.ext;change T x+Δ*a.val=T x+Δ*b.val;rw [e];simp
      have E : f a=f b := congrArg W.path U
      have T : (⟨(f a).val,H a ⟨le_rfl,ab⟩⟩:N)=⟨(f b).val,H b ⟨ab,le_rfl⟩⟩ :=
        Subtype.ext (congrArg (fun w:D=>w.val) E)
      rw [T]
      exact Relation.ReflTransGen.refl
    have pos : 0<Δ := lt_of_le_of_ne Δ0 (Ne.symm e)
    have H' (t:Icc (T x) (T y)) (J:t.val∈Icc (u a).val (u b).val) : (W.path t).val∈N := by
      let s:ActualClockUnitInterval:=⟨(t.val-T x)/Δ,div_nonneg (sub_nonneg.mpr t.property.1) Δ0,
        (div_le_one pos).2 (sub_le_sub_right t.property.2 _)⟩
      have S : u s=t := by
        apply Subtype.ext
        change T x+Δ*((t.val-T x)/Δ)=t.val
        field_simp [e]; ring
      have L : a.val≤s.val := (le_div_iff₀ pos).2 (by
        have k:=J.1
        change T x+Δ*a.val≤t.val at k
        linarith only [k])
      have R : s.val≤b.val := (div_le_iff₀ pos).2 (by
        have k:=J.2
        change t.val≤T x+Δ*b.val at k
        linarith only [k])
      have B : (W.path (u s)).val∈N := H s ⟨L,R⟩
      rwa [S] at B
    exact W.confined (u a) (u b) (mon a b ab) N H'
  · intro s t
    have E (a b:ActualClockUnitInterval) (ab:a≤b) : dist (f a) (f b)≤(K*Δ)*dist a b := by
      have H := W.speed (u a) (u b) (mon a b ab)
      change dist (f a) (f b)≤K*((T x+Δ*b.val)-(T x+Δ*a.val)) at H
      refine H.trans_eq ?_
      change K*((T x+Δ*b.val)-(T x+Δ*a.val))=K*Δ*dist a.val b.val
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show a.val≤b.val from ab))]
      ring
    rcases le_total s t with h|h
    · exact E s t h
    · simpa only [dist_comm] using E t s h

end ActualNativeClockedCausalWord
end
end EMClassification
#print axioms EMClassification.ActualNativeClockedCausalWord.normalized_endpoints
#print axioms EMClassification.ActualNativeClockedCausalWord.normalized_clocked_causality_and_price
