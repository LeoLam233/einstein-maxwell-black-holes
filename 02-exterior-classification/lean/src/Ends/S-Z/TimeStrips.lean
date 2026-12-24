import C30RSeatEndsSheetDomain
import TOD6_OTHER_END_ACTUAL_A_COMPACT_SINGLE_SHEET_ZERO_SECTION_AND_ITS_TRUE_UNIFORM_AFFINE_ADVANCE_GIVE_ONE_COMMON_STRICT_TRANSITION_RADIUS_AND_REAL_FORWARD_AND_BACKWARD_THRESHOLD_TIMES_R2
open Set Filter Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- A single physical transition width works for every swept ray. Each point
of the attained sheet has an honest neighbourhood ALL of whose stationary
trajectories leave that strip on their proper sides at two uniform times.
No radius-dependent cutoff time, compact orbit model, or sign of the
instantaneous drift is assumed. -/
theorem actual_swept_affine_sheet_has_a_single_cutoff_strip_and_locally_uniform_stationary_entry_and_exit_times
    {C:Type*}[TopologicalSpace C][CompactSpace C][Nonempty C]
    (P:ℝ→C→C)(d:ℝ→C→ℝ×ℝ)(dc:Continuous (fun z:ℝ×C=>d z.1 z.2))
    (pos:∀s y,0<(d s y).2)(zero:∀y,d 0 y=(0,1))
    (coc:∀s t y,d (s+t) (P s y)=affinePairComposition (d s (P s y)) (d t y))
    (A:ℝ)(ap:0<A)(inc:∀s t:ℝ,A≤t-s→∀y,(d s y).1<(d t y).1):
    let I:=fun y:C=>range (fun s:ℝ=>(d s y).1)
    let Ω:Set (ℝ×C):={z|z.1∈I z.2}
    let act:=fun (s:ℝ)(w:ℝ×C)=>(readLift (d s (P s w.2)) w.1,P s w.2)
    ∃δ>0, (∀y,δ<(d A y).1 ∧ (d (-A) y).1< -δ) ∧
     ∀w∈Ω,∃T:ℝ,0≤T ∧ ∀ᶠ v:ℝ×C in 𝓝 w,
       (∀s:ℝ,T≤s→δ<(act s v).1) ∧ (∀s:ℝ,s≤ -T→(act s v).1< -δ):=by
  intro I Ω act
  obtain ⟨δ,dp,far⟩:=a_compact_physical_zero_section_and_its_uniform_large_time_strict_affine_advance_pay_a_single_positive_transition_width_and_two_uniform_strict_tail_bounds_in_both_time_orientations (fun z:ℝ×C=>(d z.1 z.2).1) dc.fst (fun y=>congrArg Prod.fst (zero y)) A ap inc
  refine ⟨δ,dp,fun y=>⟨(far y).1,(far y).2.1⟩,?_⟩
  intro w hw
  obtain ⟨t,hit⟩:=hw
  let lo:=t-A;let hi:=t+A
  have left:(d lo w.2).1<w.1:=by rw [←hit];apply inc;dsimp [lo];linarith
  have right:w.1<(d hi w.2).1:=by rw [←hit];apply inc;dsimp [hi];linarith
  have cut(s:ℝ):Continuous (fun z:ℝ×C=>(d s z.2).1):=dc.fst.comp (continuous_const.prodMk continuous_snd)
  have ol:IsOpen {z:ℝ×C|(d lo z.2).1<z.1}:=isOpen_lt (cut lo) continuous_fst
  have oh:IsOpen {z:ℝ×C|z.1<(d hi z.2).1}:=isOpen_lt continuous_fst (cut hi)
  let T:=2*A+|lo|+|hi|
  refine ⟨T,by dsimp [T];positivity,?_⟩
  filter_upwards [ol.mem_nhds left,oh.mem_nhds right] with v l h
  have strict(s:ℝ):StrictMono (readLift (d s (P s v.2))):=by
    intro x y xy;change x/(d s (P s v.2)).2+(d s (P s v.2)).1<y/(d s (P s v.2)).2+(d s (P s v.2)).1
    linarith [div_lt_div_of_pos_right xy (pos s (P s v.2))]
  have graph(s a:ℝ):readLift (d s (P s v.2)) (d a v.2).1=(d (s+a) (P s v.2)).1:=(congrArg Prod.fst (coc s a v.2)).symm
  constructor
  · intro s hs
    have large:2*A≤s+lo:=by dsimp [T] at hs;linarith [neg_abs_le lo,abs_nonneg hi]
    exact ((far (P s v.2)).2.2.1 (s+lo) large).trans ((graph s lo) ▸ (strict s l))
  · intro s hs
    have small:s+hi≤ -(2*A):=by dsimp [T] at hs;linarith [le_abs_self hi,abs_nonneg lo]
    exact ((graph s hi) ▸ (strict s h)).trans ((far (P s v.2)).2.2.2 (s+hi) small)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_swept_affine_sheet_has_a_single_cutoff_strip_and_locally_uniform_stationary_entry_and_exit_times
