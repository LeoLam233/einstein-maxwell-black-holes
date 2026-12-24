import INPUT_FOUNDATION
import Mathlib.Tactic.Linarith

/-! A literal causal word indexed by its own physical clock. Joining
two such physical words preserves the same bounded speed and the
actual arbitrarily confined subword relation, including the seam. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M]

structure ActualNativeClockedCausalWord
    (g:MetricField M) (V:(x:M)→TVec x) (D:Set M) (T:D→ℝ) (K:ℝ) (x y:D) where
  order : T x≤T y
  path : Icc (T x) (T y)→D
  start : path ⟨T x,le_rfl,order⟩=x
  stop : path ⟨T y,order,le_rfl⟩=y
  sameClock : ∀t,T (path t)=t.val
  speed : ∀ s t, s.val≤t.val→dist (path s) (path t)≤K*(t.val-s.val)
  confined : ∀ (a b:Icc (T x) (T y)) (h:a.val≤b.val) (N:Set M)
      (H:∀t:Icc (T x) (T y),t.val∈Icc a.val b.val→(path t).val∈N),
      CausalIn g V N ⟨(path a).val,H a ⟨le_rfl,h⟩⟩ ⟨(path b).val,H b ⟨h,le_rfl⟩⟩

namespace ActualNativeClockedCausalWord
variable {g:MetricField M} {V:(x:M)→TVec x} {D:Set M} {T:D→ℝ} {K:ℝ}

def refl (x:D) (K0:0≤K) : ActualNativeClockedCausalWord g V D T K x x where
  order:=le_rfl
  path:=fun _=>x
  start:=rfl
  stop:=rfl
  sameClock:=fun t=>le_antisymm t.property.1 t.property.2
  speed:=fun _ _ h=>by rw [dist_self];exact mul_nonneg K0 (sub_nonneg.mpr h)
  confined:=fun _ _ _ _ _=>Relation.ReflTransGen.refl

def join {x y z:D} (a:ActualNativeClockedCausalWord g V D T K x y)
    (b:ActualNativeClockedCausalWord g V D T K y z) : ActualNativeClockedCausalWord g V D T K x z := by
  let I:=Icc (T x) (T z)
  let c:=fun t:I=>
    if h:t.val≤T y then a.path ⟨t.val,t.property.1,h⟩
      else b.path ⟨t.val,le_of_not_ge h,t.property.2⟩
  let mid:I:=⟨T y,a.order,b.order⟩
  have LA (s:I) (h:s.val≤T y) :
      c s=a.path ⟨s.val,s.property.1,h⟩ := dite_eq_left h
  have CM : c mid=y := (LA mid (le_refl (T y))).trans a.stop
  have RB (s:I) (h:T y≤s.val) :
      c s=b.path ⟨s.val,h,s.property.2⟩ := by
    rcases h.eq_or_lt with e|e
    · have q : s=mid := Subtype.ext e.symm
      subst s
      exact CM.trans b.start.symm
    · exact dite_eq_right (not_le_of_gt e)
  have cv (s:I) : T (c s)=s.val := by
    rcases le_total s.val (T y) with h|h
    · rw [LA s h]
      exact a.sameClock _
    · rw [RB s h]
      exact b.sameClock _
  refine ⟨a.order.trans b.order,c,(LA _ a.order).trans a.start,(RB _ b.order).trans b.stop,cv,?_,?_⟩
  · intro s t st
    by_cases h:t.val≤T y
    · rw [LA s (st.trans h),LA t h]
      exact a.speed _ _ st
    have tR : T y≤t.val := le_of_not_ge h
    by_cases h':T y≤s.val
    · rw [RB s h',RB t tR]
      exact b.speed _ _ st
    have sL : s.val≤T y := le_of_not_ge h'
    have P : dist (c s) y≤K*(T y-s.val) := by
      have P := a.speed ⟨s.val,s.property.1,sL⟩ ⟨T y,a.order,le_rfl⟩ sL
      rw [a.stop] at P
      rw [LA s sL]
      exact P
    have Q : dist y (c t)≤K*(t.val-T y) := by
      have Q := b.speed ⟨T y,le_rfl,b.order⟩ ⟨t.val,tR,t.property.2⟩ tR
      rw [b.start] at Q
      rw [RB t tR]
      exact Q
    exact (dist_triangle (c s) y (c t)).trans
      ((add_le_add P Q).trans_eq (by ring))
  · intro s t st N H
    have left (u v:I) (uv:u.val≤v.val) (Lv:v.val≤T y)
        (F:∀k:I,k.val∈Icc u.val v.val→(c k).val∈N) :
        CausalIn g V N ⟨(c u).val,F u ⟨le_rfl,uv⟩⟩ ⟨(c v).val,F v ⟨uv,le_rfl⟩⟩ := by
      let i:Icc (T x) (T y):=⟨u.val,u.property.1,uv.trans Lv⟩
      let j:Icc (T x) (T y):=⟨v.val,v.property.1,Lv⟩
      have m (k:Icc (T x) (T y)) (Kk:k.val∈Icc i.val j.val) : (a.path k).val∈N := by
        let z:I:=⟨k.val,k.property.1,k.property.2.trans b.order⟩
        have E : c z=a.path k := LA z k.property.2
        exact E ▸ F z Kk
      have C := a.confined i j uv N m
      have eu : (⟨(a.path i).val,m i ⟨le_rfl,uv⟩⟩:N)=⟨(c u).val,F u ⟨le_rfl,uv⟩⟩ :=
        Subtype.ext (congrArg (fun p:D=>p.val) (LA u (uv.trans Lv)).symm)
      have ev : (⟨(a.path j).val,m j ⟨uv,le_rfl⟩⟩:N)=⟨(c v).val,F v ⟨uv,le_rfl⟩⟩ :=
        Subtype.ext (congrArg (fun p:D=>p.val) (LA v Lv).symm)
      rwa [eu,ev] at C
    have right (u v:I) (uv:u.val≤v.val) (Ru:T y≤u.val)
        (F:∀k:I,k.val∈Icc u.val v.val→(c k).val∈N) :
        CausalIn g V N ⟨(c u).val,F u ⟨le_rfl,uv⟩⟩ ⟨(c v).val,F v ⟨uv,le_rfl⟩⟩ := by
      let i:Icc (T y) (T z):=⟨u.val,Ru,u.property.2⟩
      let j:Icc (T y) (T z):=⟨v.val,Ru.trans uv,v.property.2⟩
      have m (k:Icc (T y) (T z)) (Kk:k.val∈Icc i.val j.val) : (b.path k).val∈N := by
        let z:I:=⟨k.val,a.order.trans k.property.1,k.property.2⟩
        have E : c z=b.path k := RB z k.property.1
        exact E ▸ F z Kk
      have C := b.confined i j uv N m
      have eu : (⟨(b.path i).val,m i ⟨le_rfl,uv⟩⟩:N)=⟨(c u).val,F u ⟨le_rfl,uv⟩⟩ :=
        Subtype.ext (congrArg (fun p:D=>p.val) (RB u Ru).symm)
      have ev : (⟨(b.path j).val,m j ⟨uv,le_rfl⟩⟩:N)=⟨(c v).val,F v ⟨uv,le_rfl⟩⟩ :=
        Subtype.ext (congrArg (fun p:D=>p.val) (RB v (Ru.trans uv)).symm)
      rwa [eu,ev] at C
    by_cases tL:t.val≤T y
    · exact left s t st tL H
    by_cases sR:T y≤s.val
    · exact right s t st sR H
    have sM : s.val≤mid.val := le_of_not_ge sR
    have Mt : mid.val≤t.val := le_of_not_ge tL
    exact (left s mid sM (le_refl (T y)) (fun k K=>H k ⟨K.1,K.2.trans Mt⟩)).trans
      (right mid t Mt (le_refl (T y)) (fun k K=>H k ⟨sM.trans K.1,K.2⟩))

end ActualNativeClockedCausalWord
end
end EMClassification
#print axioms EMClassification.ActualNativeClockedCausalWord.refl
#print axioms EMClassification.ActualNativeClockedCausalWord.join
