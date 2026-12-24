import TOD4_TOD5_GRAPH_ACTUAL_ONE_DIAGONAL_LIMIT_GLUES_ITS_TRUE_STATIONARY_HEIGHT_AND_EVERY_WRITTEN_LOCAL_PHYSICAL_GERM_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section

set_option maxHeartbeats 15000000 in
/-- C30R, Lemma graphcompact and the last paragraph of Proposition
hgraph. Use local compactness on every fixed (buffered) part of the
same stationary product. One diagonal subsequence converges simultaneously
in original heights and in the original physical lapse evaluations.
Overlaps agree on the same graph germs; it is the actual lapse of those
germs, not an independently glued scalar. A positive lower lapse on
each compact piece and the physical parameter-dependent upper pressure
then pass to the same smooth maximal graph. No uniform lower lapse at
any inner end or uniform asymptotic estimates as s tends to zero enter. -/
theorem actualGraph_one_stationary_diagonal_gives_the_same_smooth_global_height_and_its_actual_lapse_with_both_bounds
    {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (P : ℕ→Set B) (Po : ∀ k,IsOpen (P k)) (cover : ∀ x,∃ k,x∈P k)
    (u N m : ℕ→B→ℝ) (m₀ : B→ℝ)
    (geomLapse : B→(SpaceModel→ℝ)→ℝ)
    (geomEq : B→(SpaceModel→ℝ)→Prop)
    (lapseGerm : ∀ x (v w : SpaceModel→ℝ),
      v =ᶠ[𝓝 ((extChartAt CutModel x) x)] w → geomLapse x v=geomLapse x w)
    (equationGerm : ∀ x (v w : SpaceModel→ℝ),
      v =ᶠ[𝓝 ((extChartAt CutModel x) x)] w → geomEq x w→geomEq x v)
    (localCompact : ∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→
      ∃ (s : ℕ→ℕ) (w : B→ℝ),StrictMono s ∧ ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ w (P k) ∧
        ∀ x∈P k,geomEq x (w∘(extChartAt CutModel x).symm) ∧
          Tendsto (fun n=>(u (r (s n)) x,N (r (s n)) x)) atTop
            (𝓝 (w x,geomLapse x (w∘(extChartAt CutModel x).symm))))
    (lower : ∀ k,∃ e>0,∀ᶠ n in atTop,∀ x∈P k,e≤N n x)
    (upper : ∀ x,∀ᶠ n in atTop,N n x≤m n x)
    (upperL : ∀ x,Tendsto (fun n=>m n x) atTop (𝓝 (m₀ x))) :
    ∃ (d : ℕ→ℕ) (w : B→ℝ),StrictMono d ∧ ContMDiff CutModel 𝓘(ℝ,ℝ) ∞ w ∧
      ∀ x,
        let p := w∘(extChartAt CutModel x).symm
        let L := geomLapse x p
        geomEq x p∧0<L∧L≤m₀ x∧
          Tendsto (fun n=>(u (d n) x,N (d n) x)) atTop (𝓝 (w x,L)) := by
  classical
  let X k := (P k)→ℝ×ℝ
  let v (k n : ℕ) : X k := fun x=>(u n x.val,N n x.val)
  have pre (k : ℕ) (r : ℕ→ℕ) (rr : StrictMono r) :
      ∃ (s : ℕ→ℕ) (a : X k),StrictMono s∧Tendsto (fun n=>v k (r (s n))) atTop (𝓝 a) := by
    obtain ⟨s,w,ss,_,L⟩ := localCompact k r rr
    let a : X k := fun x=>(w x.val,geomLapse x.val (w∘(extChartAt CutModel x.val).symm))
    refine ⟨s,a,ss,tendsto_pi_nhds.mpr ?_⟩
    intro x
    exact (L x.val x.property).2
  obtain ⟨d,a,dd,D⟩ := actualGraph_one_diagonal_for_all_exhaustion_readouts X v pre
  have patch (k : ℕ) :
      ∃ w : B→ℝ,ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ w (P k) ∧
        ∀ x∈P k,geomEq x (w∘(extChartAt CutModel x).symm) ∧
          Tendsto (fun n=>(u (d n) x,N (d n) x)) atTop
            (𝓝 (w x,geomLapse x (w∘(extChartAt CutModel x).symm))) := by
    obtain ⟨s,w,ss,Xs,A⟩ := localCompact k d dd
    refine ⟨w,Xs,?_⟩
    intro x Xx
    let z : P k := ⟨x,Xx⟩
    have T : Tendsto (fun n=>(u (d n) x,N (d n) x)) atTop (𝓝 (a k z)) :=
      tendsto_pi_nhds.mp (D k) z
    have L := (A x Xx).2
    have E : (w x,geomLapse x (w∘(extChartAt CutModel x).symm))=a k z :=
      tendsto_nhds_unique L (T.comp ss.tendsto_atTop)
    exact ⟨(A x Xx).1,E.symm ▸ T⟩
  choose w ws Pw using patch
  have height (k : ℕ) (x : B) (Xx : x∈P k) :
     Tendsto (fun n=>u (d n) x) atTop (𝓝 (w k x)) :=
    continuous_fst.continuousAt.tendsto.comp (Pw k x Xx).2
  obtain ⟨W,WS,WL,germ,PDE⟩ :=
    actualGraph_the_same_diagonal_limit_is_one_global_smooth_stationary_height_with_all_its_original_written_local_germs
      P Po cover u d w ws height geomEq equationGerm (fun k x Xx=>(Pw k x Xx).1)
  refine ⟨d,W,dd,WS,?_⟩
  intro x p L
  obtain ⟨k,Xx⟩ := cover x
  have H : W x=w k x := tendsto_nhds_unique (WL x) (height k x Xx)
  have E : L=geomLapse x (w k∘(extChartAt CutModel x).symm) := lapseGerm x _ _ (germ k x Xx)
  have Lpair : Tendsto (fun n=>(u (d n) x,N (d n) x)) atTop (𝓝 (W x,L)) := by
    rw [H,E]
    exact (Pw k x Xx).2
  have LN : Tendsto (fun n=>N (d n) x) atTop (𝓝 L) :=
    continuous_snd.continuousAt.tendsto.comp Lpair
  have sd : Tendsto d atTop atTop := dd.tendsto_atTop
  obtain ⟨e,e₀,A⟩ := lower k
  have lowerTail : ∀ᶠ n in atTop,e≤N (d n) x :=
    (sd.eventually A).mono (fun _ J=>J x Xx)
  have et : Tendsto (fun _ : ℕ=>e) atTop (𝓝 e) := tendsto_const_nhds
  have eL : e≤L := le_of_tendsto_of_tendsto et LN lowerTail
  have UB : L≤m₀ x := le_of_tendsto_of_tendsto LN ((upperL x).comp sd) (sd.eventually (upper x))
  exact ⟨PDE x,e₀.trans_le eL,UB,Lpair⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_one_stationary_diagonal_gives_the_same_smooth_global_height_and_its_actual_lapse_with_both_bounds
