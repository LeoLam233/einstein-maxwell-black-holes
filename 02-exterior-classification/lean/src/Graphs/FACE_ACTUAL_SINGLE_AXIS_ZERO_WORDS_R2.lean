import TOD4_GRAPH_FACE_ACTUAL_SINGLE_AXIS_ZERO_EXTENSION_R2

/-! All true derivatives after the certified one-axis extension
are exactly the zero extensions of the original derivatives,
including on the interface itself. This is the consumer for the
second null axis in the original quadrant. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFace_axisWord_zero (I : List Ix4) :
    actualFaceAxisWord actualFaceAmbientAxis I (fun _=>0)=fun _=>0 := by
  induction I with
  | nil => rfl
  | cons i I ih => simp [actualFaceAxisWord,ih]

set_option maxHeartbeats 1500000 in
theorem actualFace_same_single_zero_extension_reads_words
    (k : Ix4) (f : SpaceTimeModel→ℝ) (O : Opens SpaceTimeModel)
    (h : ContDiffOn ℝ ∞ f (O ⊓ actualFaceSinglePositive k : Opens SpaceTimeModel))
    (quad : ∀ p∈O,p k=0→∀ I : List Ix4,∃ C≥0,
      ∀ᶠ y in 𝓝 p,0<y k→|actualFaceAxisWord actualFaceAmbientAxis I f y|≤C*(y k)^2) :
    ∀ I : List Ix4,EqOn
      (actualFaceAxisWord actualFaceAmbientAxis I (actualFaceSingleZeroExtension k f))
      (actualFaceSingleZeroExtension k (actualFaceAxisWord actualFaceAmbientAxis I f)) O := by
  let g := actualFaceSingleZeroExtension k f
  let P : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) k
  have smooth := actualFace_same_single_zero_extension_is_smooth k f O h quad
  have pos (x : SpaceTimeModel) (hx : 0<x k) : g=ᶠ[𝓝 x]f := by
    filter_upwards [(isOpen_lt continuous_const P.continuous).mem_nhds hx] with y hy
    exact ite_eq_left (show 0<y k from hy)
  have neg (x : SpaceTimeModel) (hx : x k<0) : g=ᶠ[𝓝 x](fun _=>0) := by
    filter_upwards [(isOpen_lt P.continuous continuous_const).mem_nhds hx] with y hy
    exact ite_eq_right (not_lt.mpr (show y k≤0 from hy.le))
  have negW (I : List Ix4) (x : SpaceTimeModel) (hx : x k<0) :
      actualFaceAxisWord actualFaceAmbientAxis I g x=0 := by
    have G := (actualFace_axisWord_germ_congr actualFaceAmbientAxis I (neg x hx)).self_of_nhds
    rwa [actualFace_axisWord_zero I] at G
  intro I x hx
  rcases lt_trichotomy (x k) 0 with n|z|p
  · change actualFaceAxisWord actualFaceAmbientAxis I g x=
      if 0<x k then actualFaceAxisWord actualFaceAmbientAxis I f x else 0
    rw [ite_eq_right (not_lt.mpr n.le)]
    exact negW I x n
  · let a := fun n : ℕ=>1/((n:ℝ)+1)
    let q := fun n=>x-a n • actualFaceAmbientAxis k
    have qpos (n : ℕ) : 0<a n := by dsimp [a]; positivity
    have limA : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have t₁ : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x) := tendsto_const_nhds
    have t₂ : Tendsto (fun _ : ℕ=>actualFaceAmbientAxis k) atTop (𝓝 (actualFaceAmbientAxis k)) := tendsto_const_nhds
    have lim : Tendsto q atTop (𝓝 x) := by
      simpa only [q,zero_smul,sub_zero] using t₁.sub (limA.smul t₂)
    have qn (n : ℕ) : q n k<0 := by
      change x k-a n*actualFaceAmbientAxis k k<0
      rw [actualFaceAmbientAxis_read,ite_eq_left rfl, mul_one,z,zero_sub]
      exact neg_lt_zero.mpr (qpos n)
    have d := (actualFace_actualAxisWord_is_smooth actualFaceAmbientAxis I O g smooth).continuousOn
    have c := d.continuousAt (O.isOpen.mem_nhds hx)
    have t := c.tendsto.comp lim
    have w : ∀ n,actualFaceAxisWord actualFaceAmbientAxis I g (q n)=0 := fun n=>negW I (q n) (qn n)
    have t0 : Tendsto (fun n=>actualFaceAxisWord actualFaceAmbientAxis I g (q n)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(w n).symm))
    have e := tendsto_nhds_unique t t0
    change actualFaceAxisWord actualFaceAmbientAxis I g x=
      if 0<x k then actualFaceAxisWord actualFaceAmbientAxis I f x else 0
    rw [z,ite_eq_right (lt_irrefl 0)]
    exact e
  · change actualFaceAxisWord actualFaceAmbientAxis I g x=
      if 0<x k then actualFaceAxisWord actualFaceAmbientAxis I f x else 0
    rw [ite_eq_left p]
    exact (actualFace_axisWord_germ_congr actualFaceAmbientAxis I (pos x p)).self_of_nhds

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_same_single_zero_extension_reads_words
