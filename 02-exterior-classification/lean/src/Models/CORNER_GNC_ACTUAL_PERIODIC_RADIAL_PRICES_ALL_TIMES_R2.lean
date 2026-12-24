import TOD2_CORNER_GNC_ACTUAL_ALL_FLAT_WORDS_COMPACT_RADIAL_PRICE_R3
import Mathlib.Algebra.Ring.Periodic

/-! A closed fundamental slab is enough for all real Gaussian
times. The representative is the exact integer return of the
original coefficient, and has precisely the same radial coordinate. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open EMClassification.Tod3.StationaryRicci
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_same_period_carries_all_ordinary_words
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ) (S:ContDiffOn ℝ ∞ f O)
    (P:ℝ) (T:∀x∈O,x+P • eAxis 0∈O) (Per:∀x∈O,f (x+P • eAxis 0)=f x) (I:List Ix4) :
    ContDiffOn ℝ ∞ (gncActualOrdinaryWord I f) O ∧
      ∀x∈O,gncActualOrdinaryWord I f (x+P • eAxis 0)=gncActualOrdinaryWord I f x := by
  induction I with
  | nil => exact ⟨S,Per⟩
  | cons i I ih =>
      refine ⟨gnc_actual_smooth_partial_on_open _ O o ih.1 i,fun x X=>?_⟩
      exact gnc_actual_periodic_physical_partial_same_translation _ O o ih.1 P ih.2 x X (T x X) i

theorem gnc_actual_same_period_fundamental_representative
    (O:Set SpaceTimeModel) (f:SpaceTimeModel→ℝ)
    (P:ℝ) (P0:0<P) (T:∀x∈O,∀s:ℝ,x+s • eAxis 0∈O)
    (Per:∀x∈O,f (x+P • eAxis 0)=f x) (x:SpaceTimeModel) (X:x∈O) :
    ∃z∈O,axisRead 0 z∈Icc (0:ℝ) P ∧ axisRead 1 z=axisRead 1 x ∧ f z=f x := by
  let v:=axisRead 0 x
  let m:ℤ:=⌊v/P⌋
  let z:=x+(-((m:ℝ)*P)) • eAxis 0
  have ex : axisRead 0 (eAxis 0)=1 := by simp [axisRead,eAxis]
  have er : axisRead 1 (eAxis 0)=0 := by simp [axisRead,eAxis]
  have z0 : axisRead 0 z=v-(m:ℝ)*P := by
    unfold z
    rw [map_add,map_smul,ex,smul_eq_mul,mul_one,sub_eq_add_neg]
  have z1 : axisRead 1 z=axisRead 1 x := by
    unfold z
    rw [map_add,map_smul,er,smul_zero,add_zero]
  have L : (m:ℝ)≤v/P := Int.floor_le _
  have U : v/P<(m:ℝ)+1 := Int.lt_floor_add_one _
  have M0 : (m:ℝ)*P≤v := (le_div_iff₀ P0).1 L
  have M1 : v<((m:ℝ)+1)*P := (div_lt_iff₀ P0).1 U
  have Fn : Function.Periodic (fun t:ℝ=>f (x+t • eAxis 0)) P := by
    intro t
    simp only [add_smul,←add_assoc]
    exact Per (x+t • eAxis 0) (T x X t)
  have Ez : f z=f x := by
    have Q := Fn.sub_int_mul_eq (x:=0) m
    simpa only [zero_sub,zero_smul,add_zero,z] using Q
  refine ⟨z,T x X _,?_,z1,Ez⟩
  rw [z0]
  constructor
  · linarith only [M0]
  · linarith only [M1]

theorem gnc_actual_original_periodic_flat_words_uniform_radial_price
    (O S₀:Set SpaceTimeModel) (o:IsOpen O) (inc:S₀⊆O)
    (T:∀x∈S₀,∀s:ℝ,x+s • eAxis 0∈S₀) (TO:∀x∈O,∀s:ℝ,x+s • eAxis 0∈O)
    (P:ℝ) (P0:0<P)
    (Kc:IsCompact {x∈S₀|axisRead 0 x∈Icc (0:ℝ) P})
    (Kseg:∀x∈{x∈S₀|axisRead 0 x∈Icc (0:ℝ) P},
      MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) {z∈S₀|axisRead 0 z∈Icc (0:ℝ) P})
    (f:SpaceTimeModel→ℝ) (F:ContDiffOn ℝ ∞ f O)
    (Per:∀x∈O,f (x+P • eAxis 0)=f x) (H:∀n:ℕ,gncRealSheetVanishBelow O f n)
    (I:List Ix4) (n:ℕ) :
    ∃C≥0,∀x∈S₀,|gncActualOrdinaryWord I f x|≤C*|axisRead 1 x|^n := by
  let K:={x∈S₀|axisRead 0 x∈Icc (0:ℝ) P}
  obtain ⟨C,C0,Bound⟩ := gnc_actual_original_every_arbitrary_word_has_compact_radial_price O K o
    (fun x (X:x∈K)=>inc X.1) Kc Kseg f F H I n
  have WP := (gnc_actual_same_period_carries_all_ordinary_words O o f F P (fun x X=>TO x X P) Per I).2
  refine ⟨C,C0,fun x X=>?_⟩
  obtain ⟨z,Z,V,R,E⟩ := gnc_actual_same_period_fundamental_representative S₀
    (gncActualOrdinaryWord I f) P P0 T (fun y Y=>WP y (inc Y)) x X
  rw [←E,←R]
  exact Bound z ⟨Z,V⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_same_period_fundamental_representative
#print axioms EMClassification.WedgeEdge.gnc_actual_original_periodic_flat_words_uniform_radial_price

