import C30RTod5TheOriginalRecenteredBadRoomsPayTheStationaryLapseOnEveryTrueCompactPieceR3

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology
noncomputable section

private def c30rTod5ReadOnlyClamp (r : ℝ) (z : SpaceModel) : SpaceModel :=
  (r/max r ‖z‖) • z

private theorem c30rTod5ReadOnlyClamp_continuous {r : ℝ} (R : 0<r) :
    Continuous (c30rTod5ReadOnlyClamp r) := by
  have den : ∀ z : SpaceModel,0<max r ‖z‖ := fun z=>R.trans_le (le_max_left _ _)
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun z=>(den z).ne')).smul continuous_id

private theorem c30rTod5ReadOnlyClamp_within {r : ℝ} (R : 0<r) (z : SpaceModel) :
    ‖c30rTod5ReadOnlyClamp r z‖≤r := by
  have h : 0<max r ‖z‖ := R.trans_le (le_max_left _ _)
  have h₀ : 0≤r/max r ‖z‖ := div_nonneg R.le h.le
  unfold c30rTod5ReadOnlyClamp
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
  exact (mul_le_mul_of_nonneg_left (le_max_right r ‖z‖) h₀).trans_eq
    (div_mul_cancel₀ _ h.ne')

private theorem c30rTod5ReadOnlyClamp_unaltered {r : ℝ} (R : 0<r) {z : SpaceModel}
    (Z : ‖z‖≤r) : c30rTod5ReadOnlyClamp r z=z := by
  unfold c30rTod5ReadOnlyClamp
  rw [max_eq_left Z,div_self R.ne',one_smul]

/-- Chart read on the same physical labels. The auxiliary continuation
outside the retained coordinate ball only gives a total continuous
reader for the local compactness book. No geometric graph, field or
weak equation is extended or compared there. -/
def c30rTod5ActualCenteredBadRoomRead {B : Type*} [TopologicalSpace B]
    (e : OpenPartialHomeomorph B SpaceModel) (x : B) (r : ℝ) : SpaceModel→B :=
  fun z=>e.symm (e x+c30rTod5ReadOnlyClamp r z)

theorem c30rTod5_the_centered_true_bad_room_reader_has_no_altered_labels_on_its_retained_ball
    {B : Type*} [TopologicalSpace B]
    (e : OpenPartialHomeomorph B SpaceModel) (x : B) (X : x∈e.source)
    (r : ℝ) (R : 0<r) (inChart : closedBall (e x) r⊆e.target) :
    let f := c30rTod5ActualCenteredBadRoomRead e x r
    Continuous f ∧ f 0=x ∧
    (∀ z∈closedBall (0:SpaceModel) r,f z=e.symm (e x+z)) ∧
    ∀ q : ℕ→B,Tendsto q atTop (𝓝 x)→
      let q₀ := fun n=>e (q n)-e x
      Tendsto q₀ atTop (𝓝 (0:SpaceModel)) ∧ ∀ᶠ n in atTop,f (q₀ n)=q n := by
  intro f
  let a := fun z : SpaceModel=>e x+c30rTod5ReadOnlyClamp r z
  have aC : Continuous a := continuous_const.add (c30rTod5ReadOnlyClamp_continuous R)
  have aT (z : SpaceModel) : a z∈e.target := by
    apply inChart
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    change ‖e x+c30rTod5ReadOnlyClamp r z-e x‖≤r
    have E : e x+c30rTod5ReadOnlyClamp r z-e x=c30rTod5ReadOnlyClamp r z := by abel
    rw [E]
    exact c30rTod5ReadOnlyClamp_within R z
  have fC : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (e.symm.continuousAt (aT z)).comp aC.continuousAt
  have eq (z : SpaceModel) (Z : z∈closedBall (0:SpaceModel) r) :
      f z=e.symm (e x+z) := by
    have zP : ‖z‖≤r := by simpa only [dist_zero_right] using (mem_closedBall.mp Z)
    change e.symm (e x+c30rTod5ReadOnlyClamp r z)=_
    rw [c30rTod5ReadOnlyClamp_unaltered R zP]
  have q0 : f 0=x := by
    rw [eq _ (mem_closedBall_self R.le),add_zero,e.left_inv X]
  refine ⟨fC,q0,eq,?_⟩
  intro q qL q₀
  have qC : Tendsto (e∘q) atTop (𝓝 (e x)) := (e.continuousAt X).tendsto.comp qL
  have Q : Tendsto q₀ atTop (𝓝 (0:SpaceModel)) := by
    change Tendsto (fun n=>e (q n)-e x) atTop (𝓝 (0:SpaceModel))
    simpa only [Function.comp_apply,sub_self] using qC.sub (tendsto_const_nhds (x:=e x))
  refine ⟨Q,?_⟩
  filter_upwards [qL.eventually (e.open_source.eventually_mem X),
    Q.eventually (Metric.ball_mem_nhds 0 R)] with n Src N
  rw [eq _ (ball_subset_closedBall N)]
  have E : e x+q₀ n=e (q n) := by
    change e x+(e (q n)-e x)=_
    abel
  rw [E,e.left_inv Src]

/-- A cofinal moving bad-height room produced in a centered native
chart witnesses the bad height on the SAME stationary orbit labels.
Both the height and signed lapse keep the correct original readings.
The artificial total chart reader never becomes a geometric input
outside the small chart where it is exactly the original inverse. -/
theorem c30rTod5_a_native_centered_tilted_room_discharges_the_actual_global_bad_event_without_extending_its_metric
    {B : Type*} [PseudoMetricSpace B]
    (u L : ℕ→B→ℝ) (e : OpenPartialHomeomorph B SpaceModel) (x : B) (X : x∈e.source)
    (r : ℝ) (R : 0<r) (inChart : closedBall (e x) r⊆e.target)
    (i : ℕ→ℕ) (q : ℕ→B) (h : ℝ)
    (event : Tendsto (fun n=>(q n,u (i n) (q n))) atTop (𝓝 (x,h)))
    (lapse : Tendsto (fun n=>L (i n) (q n)) atTop (𝓝 0))
    (room : let f := c30rTod5ActualCenteredBadRoomRead e x r
      let q₀ := fun n=>e (q n)-e x
      let u₀ := fun n z=>u n (f z)
      let L₀ := fun n z=>L n (f z)
      Tendsto q₀ atTop (𝓝 (0:SpaceModel)) →
      Tendsto (fun n=>u₀ (i n) (q₀ n)) atTop (𝓝 h) →
      Tendsto (fun n=>L₀ (i n) (q₀ n)) atTop (𝓝 0) →
      ∃ k : ℕ→ℕ,Tendsto k atTop atTop ∧
        Nonempty (C30RLead14PhysicalBadRoom u₀ L₀ (i∘k) (q₀∘k) (0:SpaceModel) h)) :
    Nonempty (C30RLead14PhysicalBadRoom u L i q x h) := by
  let f := c30rTod5ActualCenteredBadRoomRead e x r
  let q₀ := fun n=>e (q n)-e x
  have Q : Tendsto q atTop (𝓝 x) := continuous_fst.continuousAt.tendsto.comp event
  have H : Tendsto (fun n=>u (i n) (q n)) atTop (𝓝 h) :=
    continuous_snd.continuousAt.tendsto.comp event
  obtain ⟨fc,fx,_,move⟩ := c30rTod5_the_centered_true_bad_room_reader_has_no_altered_labels_on_its_retained_ball
    e x X r R inChart
  obtain ⟨ql,E⟩ := move q Q
  obtain ⟨k,kl,⟨P⟩⟩ := room ql
    (H.congr' (E.mono fun n eq=>congrArg (u (i n)) eq.symm))
    (lapse.congr' (E.mono fun n eq=>congrArg (L (i n)) eq.symm))
  exact ⟨P.relabel_actual_same_stationary_events kl f fc fx (kl.eventually E)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_centered_true_bad_room_reader_has_no_altered_labels_on_its_retained_ball
#print axioms EMClassification.Tod4.c30rTod5_a_native_centered_tilted_room_discharges_the_actual_global_bad_event_without_extending_its_metric
