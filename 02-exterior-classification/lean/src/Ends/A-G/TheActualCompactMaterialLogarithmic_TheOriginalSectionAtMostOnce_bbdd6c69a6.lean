import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_ACTUAL_CLOSURE_OF_AN_ACAUSAL_SEPARATED_SMOOTH_SECTION_HAS_NO_CHRONOLOGICALLY_COMPARABLE_PROJECTED_EDGE_POINTS_EVEN_WHEN_TWO_ORIGINAL_LABELS_HAVE_THE_SAME_EVENT
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- A genuine strictly future-timelike physical curve on a finite real interval
has its actual endpoints chronologically ordered, not merely causally reachable. -/
theorem a_genuine_future_timelike_real_logarithmic_subarc_strictly_orders_its_physical_endpoints
    (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M)(a b:ℝ)(lt:a<b)
    (arc:∀t∈Icc a b,MDifferentiableAt RModel STModel c t ∧ FutureTimelike H.g H.timeDirection (c t) (velocity c t)):
    Chronological H.g H.timeDirection (c a) (c b):=by
  let k:=positiveAffineCut a b
  have ctr:Continuous k:=by change Continuous (fun t:ℝ=>a+(b-a)*t);fun_prop
  have has:MapsTo k (Icc (0:ℝ) 1) (Icc a b):=by
    intro s hs
    change a+(b-a)*s∈Icc a b
    have l:=mul_nonneg (sub_nonneg.mpr lt.le) hs.1
    have r:=mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr lt.le)
    exact ⟨by linarith,by linarith⟩
  apply Relation.TransGen.single
  refine ⟨c∘k,?_,?_,(show ContinuousOn c (Icc a b) from fun t ht=>(arc t ht).1.continuousAt.continuousWithinAt).comp ctr.continuousOn has,?_⟩
  · simp only [Function.comp_apply,k,positiveAffineCut,mul_zero,add_zero]
  · change c (a+(b-a)*1)=c b
    congr 1;ring
  · intro s hs
    obtain ⟨md,ft⟩:=arc (k s) (has (Ioo_subset_Icc_self hs))
    have dk:MDifferentiableAt RModel RModel k s:=mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt a b s).differentiableAt
    refine ⟨md.comp s dk,?_⟩
    change FutureTimelike H.g H.timeDirection (c (k s)) (velocity (c ∘ positiveAffineCut a b) s)
    rw [velocity_positiveAffineCut c a b s md]
    have h:=sub_pos.mpr lt
    exact ⟨by simpa [map_smul,smul_eq_mul,mul_assoc] using mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg h ft.1),
      by simpa [map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg h ft.2⟩

/-- C30R L2387–2407.  Only one physical log interval [0,1] per
angular basepoint is required. The true stationary action transports
that interval to any initial log-ratio keeping the RECIPIENT angle fixed.
Concatenation then proves chronology on the whole real line; the proof
does not assume a Killing field parallel to this log-velocity, a bounded
global section height, or a fixed angular action.  The genuine acausal
section AND its closure therefore have at most one height at that angle. -/
theorem one_original_unit_interval_of_future_logarithmic_chronology_and_the_true_moving_normal_group_order_the_whole_material_normal_cylinder_at_each_fixed_angle
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}(P:ℝ→C→C)(B:ℝ→C→ℝ)(J:ℝ→C→M)
    (covers:∀l:ℝ,∀y:C,∃s:ℝ,∃m:C,B s m=l ∧ P s m=y)
    (carry:∀s l m,J (l+B s m) (P s m)=H.flow.eval s (J l m))
    (unit:∀d:ℝ,0<d→d≤1→∀m:C,Chronological H.g H.timeDirection (J 0 m) (J d m))
    (S₁:Set H.outside)(ac:∀x y:H.outside,x∈S₁→y∈S₁→CausalIn H.g H.timeDirection H.outside x y→x=y):
    (∀l h:ℝ,l<h→∀y:C,Chronological H.g H.timeDirection (J l y) (J h y)) ∧
    ∀y:C,∀l h:ℝ,J l y∈closure ((Subtype.val:H.outside→M) '' S₁)→
      J h y∈closure ((Subtype.val:H.outside→M) '' S₁)→l=h:=by
  have slide(l d:ℝ)(dp:0<d)(du:d≤1)(y:C):Chronological H.g H.timeDirection (J l y) (J (l+d) y):=by
    obtain ⟨s,m,bs,pm⟩:=covers l y
    have a:=carry s 0 m
    have b:=carry s d m
    rw [zero_add,bs,pm] at a
    rw [bs,pm,add_comm d l] at b
    rw [a,b]
    exact H.stationary_chronological s (unit d dp du m)
  have order(l h:ℝ)(lt:l<h)(y:C):Chronological H.g H.timeDirection (J l y) (J h y):=by
    obtain ⟨N,bnd⟩:=exists_nat_gt (h-l)
    let L:ℝ:=(N:ℝ)+1
    have Lp:0<L:=by dsimp only [L];positivity
    let d:ℝ:=(h-l)/L
    have dp:0<d:=div_pos (sub_pos.mpr lt) Lp
    have du:d≤1:=(div_le_one Lp).mpr (by dsimp only [L];linarith)
    have seq(n:ℕ):Chronological H.g H.timeDirection (J l y) (J (l+((n:ℝ)+1)*d) y):=by
      induction n with
      | zero => simpa only [Nat.cast_zero,zero_add,one_mul] using slide l d dp du y
      | succ n ih =>
        have step:=slide (l+((n:ℝ)+1)*d) d dp du y
        have eq:l+((n:ℝ)+1)*d+d=l+(((n+1:ℕ):ℝ)+1)*d:=by push_cast;ring
        exact eq ▸ Relation.TransGen.trans ih step
    have finish:l+L*d=h:=by dsimp only [d];field_simp [Lp.ne'];ring
    have q:=seq N
    change Chronological H.g H.timeDirection (J l y) (J (l+L*d) y) at q
    rw [finish] at q
    exact q
  refine ⟨order,?_⟩
  have closed:=(H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events S₁ ac).1
  intro y l h s t
  rcases lt_trichotomy l h with lt|eq|gt
  · exact False.elim (closed _ s _ t (order l h lt y))
  · exact eq
  · exact False.elim (closed _ t _ s (order h l gt y))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_original_unit_interval_of_future_logarithmic_chronology_and_the_true_moving_normal_group_order_the_whole_material_normal_cylinder_at_each_fixed_angle
