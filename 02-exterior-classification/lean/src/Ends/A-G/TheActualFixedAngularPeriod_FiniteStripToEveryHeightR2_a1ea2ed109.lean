import C30RSeatEndsTheActualCompactMaterialLogarithmicCylinderStaysStrictlyChronologicallyOrderedForEveryRealHeightAndMeetsEvenTheClosureOfTheOriginalSectionAtMostOnce
import Mathlib.Algebra.Field.Periodic
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The genuine old period is used here; no bound is imposed on the
section clock, on its angular derivative, or on the number of physical
translations of the finite strip. -/
theorem the_same_stationary_log_reading_on_one_true_period_strip_extends_to_all_real_logarithmic_heights
 (H:ClassificationInput (M:=M) (S:=S))(T L:ℝ)(lp:0<L)(J G:ℝ→M)
 (old:∀t,J (t+L)=H.flow.eval T (J t))(ref:∀t,G (t+L)=H.flow.eval T (G t))
 (finite:∀t∈Icc 0 L,J t=G t):∀t,J t=G t:=by
 have inject:Injective (H.flow.eval T):=by
   intro x y e
   have q:=congrArg (H.flow.eval (-T)) e
   simpa only [←H.flow.add,neg_add_cancel,H.flow.zero] using q
 have per:Function.Periodic (fun t:ℝ=>J t=G t) L:=by
   intro t
   apply propext
   change (J (t+L)=G (t+L))↔J t=G t
   rw [old,ref];exact inject.eq_iff
 intro t
 obtain ⟨u,hu,same⟩:=per.exists_mem_Ico₀ lp t
 exact Eq.mpr same (finite u ⟨hu.1,hu.2.le⟩)

/-- For the actual old spacetime the positive normal logarithm is an
ordered fibre: the whole old exterior and ordered arcs come from a
single finite period strip of its actual normal geodesics. The
stationary field itself is not assumed timelike. -/
theorem a_true_compact_strip_of_the_original_normal_logarithm_and_its_genuine_signed_stationary_period_order_its_whole_fibre_and_keep_it_in_the_original_exterior
 (H:ClassificationInput (M:=M) (S:=S))(T L:ℝ)(lp:0<L)(J:ℝ→M)
 (move:∀t,J (t+L)=H.flow.eval T (J t))
 (finite:∀t∈Icc 0 L,J t∈H.outside ∧ ∀d:ℝ,0<d→d≤1→Chronological H.g H.timeDirection (J t) (J (t+d))):
 (∀t,J t∈H.outside) ∧ (∀s t:ℝ,s<t→Chronological H.g H.timeDirection (J s) (J t)):=by
 let Good:=fun t:ℝ=> J t∈H.outside ∧ ∀d:ℝ,0<d→d≤1→Chronological H.g H.timeDirection (J t) (J (t+d))
 have back(x:M):H.flow.eval (-T) (H.flow.eval T x)=x:=by rw [←H.flow.add,neg_add_cancel,H.flow.zero]
 have per:Function.Periodic Good L:=by
   intro s
   apply propext
   change (J (s+L)∈H.outside ∧ _) ↔ J s∈H.outside ∧ _
   rw [move s]
   have hit(d:ℝ):J (s+L+d)=H.flow.eval T (J (s+d)):=by rw [show s+L+d=s+d+L by ring,move]
   constructor
   · rintro ⟨o,order⟩
     have oo:=H.outside_stationary (-T) o
     rw [back] at oo
     refine ⟨oo,?_⟩
     intro d dp de
     have p:=order d dp de;rw [hit] at p
     have q:=H.stationary_chronological (-T) p
     simpa only [back] using q
   · rintro ⟨o,order⟩
     refine ⟨H.outside_stationary T o,?_⟩
     intro d dp de;rw [hit];exact H.stationary_chronological T (order d dp de)
 have global(t:ℝ):Good t:=by
   obtain ⟨u,hu,same⟩:=per.exists_mem_Ico₀ lp t
   exact Eq.mpr same (finite u ⟨hu.1,hu.2.le⟩)
 refine ⟨fun t=>(global t).1,?_⟩
 intro l h lt
 obtain ⟨N,bnd⟩:=exists_nat_gt (h-l)
 let B:ℝ:=(N:ℝ)+1
 have bp:0<B:=by dsimp only [B];positivity
 let d:ℝ:=(h-l)/B
 have dp:0<d:=div_pos (sub_pos.mpr lt) bp
 have du:d≤1:=(div_le_one bp).mpr (by dsimp only [B];linarith)
 have seq(n:ℕ):Chronological H.g H.timeDirection (J l) (J (l+((n:ℝ)+1)*d)):=by
   induction n with
   | zero => simpa only [Nat.cast_zero,zero_add,one_mul] using (global l).2 d dp du
   | succ n ih =>
     have step:=(global (l+((n:ℝ)+1)*d)).2 d dp du
     have eq:l+((n:ℝ)+1)*d+d=l+(((n+1:ℕ):ℝ)+1)*d:=by push_cast;ring
     exact eq ▸ Relation.TransGen.trans ih step
 have finish:l+B*d=h:=by dsimp only [d];field_simp [bp.ne'];ring
 have go:=seq N
 change Chronological H.g H.timeDirection (J l) (J (l+B*d)) at go
 rwa [finish] at go
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_stationary_log_reading_on_one_true_period_strip_extends_to_all_real_logarithmic_heights
#print axioms EMClassification.C30RSeatEnds.a_true_compact_strip_of_the_original_normal_logarithm_and_its_genuine_signed_stationary_period_order_its_whole_fibre_and_keep_it_in_the_original_exterior
