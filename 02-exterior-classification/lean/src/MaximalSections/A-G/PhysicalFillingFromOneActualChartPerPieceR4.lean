import C30RTod5NativeFillingChartCocycleR2
import C30RTod5GenuinelyNonTemporalSharpFamily
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_FILLED_STATIONARY_METRIC_ITSELF_PRODUCES_ITS_TRUE_STATIC_BASE_SHIFT_AND_EXACT_ADM_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {B I J : Type*} [TopologicalSpace B] {d : B→ℝ}
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel} {S : Set ℝ}

/-- Original tensor components on ONE physical chart per piece of the
literal filling. An unchanged part, switch band and reflected model
room each register in their own chart. Only the physical overlaps of
those data are asked for, not tensor coefficients on unrelated charts. -/
structure ActualSignedPhysicalSeedCharts
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (S : Set ℝ) (J : Type*) where
  room : J→Set (ActualFillingDouble d)
  openRoom : ∀ j,IsOpen (room j)
  home : J→I
  atHome : ∀ j,room j⊆(C.chart (home j)).source
  cover : ∀ p,∃ j,p∈room j
  g : J→ℝ→SpaceModel→Matrix Ix4 Ix4 ℝ
  smooth : ∀ j a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>g j z.1 z.2 a b)
    (S×ˢ(C.chart (home j) '' room j))
  frame : ∀ j s p,s∈S→p∈room j→
    let G := g j s (C.chart (home j) p)
    G.det<0 ∧ G.transpose=G ∧
      ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 G u v=graphMinkowskiPair (F u) (F v)
  originalTime : ∀ j p,p∈room j→((g j 1 (C.chart (home j) p))⁻¹) 0 0<0
  genuineOverlap : ∀ j k s p,s∈S→p∈room j→p∈room k→
    let K := actualFillingStationaryBlock
      (actualSpatialJacobian (C.trueTransition (home j) (home k)) (C.chart (home j) p))
    g j s (C.chart (home j) p)=K.transpose*g k s (C.chart (home k) p)*K

private def c30rTod5WrittenFourMap (N : Matrix Ix4 Ix4 ℝ) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  (show SpaceTimeModel→ₗ[ℝ]SpaceTimeModel from
    { toFun := actualFillingHeightMatrixApply N
      map_add' := fun x y=>by
        apply PiLp.ext
        intro i
        change (N.mulVec ((fun j=>x j)+(fun j=>y j))) i=(N.mulVec (fun j=>x j)) i+(N.mulVec (fun j=>y j)) i
        rw [Matrix.mulVec_add,Pi.add_apply]
      map_smul' := fun c x=>by
        apply PiLp.ext
        intro i
        change (N.mulVec (c • (fun j=>x j))) i=c*(N.mulVec (fun j=>x j)) i
        rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] }).toContinuousLinearMap

private theorem c30rTod5_true_frame_change_inverse (A B : Matrix Ix4 Ix4 ℝ) (p : B*A=1) :
    LeftInverse (c30rTod5WrittenFourMap B) (c30rTod5WrittenFourMap A) := by
  intro v
  apply PiLp.ext
  intro i
  change (B.mulVec (A.mulVec (fun j=>v j))) i=v i
  rw [Matrix.mulVec_mulVec,p,Matrix.one_mulVec]

private def c30rTod5PhysicalChartNativeBlock (C : ActualPhysicalDoubleChartCover d I SpaceModel)
    (i k : I) (y : SpaceModel) : Matrix Ix4 Ix4 ℝ :=
  actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i k) y)

private theorem c30rTod5_true_stationary_columns_are_smooth_on_their_own_overlap
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (i k : I) (a b : Ix4) :
    ContDiffOn ℝ ∞ (fun y=>c30rTod5PhysicalChartNativeBlock C i k y a b)
      (C.trueTransitionDomain i k) := by
  have M := (C.true_transition_smooth i k).fderiv_of_isOpen
    (C.true_transition_domain_open i k) (m:=∞) (by simp)
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact contDiffOn_const
    | succ j => exact contDiffOn_const
  | succ a =>
    cases b using Fin.cases with
    | zero => exact contDiffOn_const
    | succ b =>
      change ContDiffOn ℝ ∞ (fun y=>actualSpatialTransferMatrix (fderiv ℝ (C.trueTransition i k) y) a b) _
      simp_rw [actual_spatial_transfer_axis]
      exact ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) a).contDiff).comp_contDiffOn
        (M.clm_apply contDiffOn_const)

set_option maxHeartbeats 0 in
/-- All original native chart coefficients, Lorentz frames, overlap
and the fixed original-time reference are generated from the one
physical tensor per actual signed patch. The true spatial Jacobian
cocycle supplies all auxiliary charts; transformed temporality in
the unchanged interior is not imposed. -/
def ActualSignedPhysicalSeedCharts.wholeGenuineFamily
    (W : ActualSignedPhysicalSeedCharts C S J) :
    ActualSignedGenuineSharpPhysicalPieces (J:=J) C S where
  region := W.room
  region_open := W.openRoom
  cover := W.cover
  tensor j s i y := let k := W.home j
    let P := c30rTod5PhysicalChartNativeBlock C i k y
    P.transpose*W.g j s (C.trueTransition i k y)*P
  smooth j i a b := by
    let k := W.home j
    let Y := (C.chart i).target∩(C.chart i).symm ⁻¹' W.room j
    let P := c30rTod5PhysicalChartNativeBlock C i k
    have into : Y⊆C.trueTransitionDomain i k := by
      intro y Y'
      exact ⟨Y'.1,W.atHome j Y'.2⟩
    have base : ContDiffOn ℝ ∞ (C.trueTransition i k) Y :=
      (C.true_transition_smooth i k).mono into
    have rebase : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>(z.1,C.trueTransition i k z.2)) (S×ˢY) :=
      contDiffOn_fst.prodMk (base.comp contDiffOn_snd (fun _ h=>h.2))
    have gp (a b : Ix4) : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>W.g j z.1 (C.trueTransition i k z.2) a b) (S×ˢY) :=
      (W.smooth j a b).comp rebase (fun z h=>⟨h.1,⟨(C.chart i).symm z.2,h.2.2,rfl⟩⟩)
    have pc (a b : Ix4) : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>P z.2 a b) (S×ˢY) :=
      ((c30rTod5_true_stationary_columns_are_smooth_on_their_own_overlap C i k a b).mono into).comp
        contDiffOn_snd (fun _ h=>h.2)
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply ContDiffOn.sum
    intro l _
    exact ((ContDiffOn.sum (fun k _=>(pc k a).mul (gp k l))).mul (pc l b))
  frame j s i y hs hy hj := by
    let p := (C.chart i).symm y
    let k := W.home j
    let P := c30rTod5PhysicalChartNativeBlock C i k y
    let Q := c30rTod5PhysicalChartNativeBlock C k i (C.chart k p)
    let G := W.g j s (C.chart k p)
    have ik := C.true_transition_reads_the_same_point i k p ((C.chart i).symm.map_source hy) (W.atHome j hj)
    have yi : C.chart i p=y := (C.chart i).right_inv hy
    have ry : C.trueTransition i k y=C.chart k p := by simpa only [yi] using ik.2
    obtain ⟨_,L,R,D⟩ := C.true_stationary_overlap_blocks i k i p ((C.chart i).symm.map_source hy)
      (W.atHome j hj) ((C.chart i).symm.map_source hy)
    change c30rTod5PhysicalChartNativeBlock C k i (C.chart k p)*
      c30rTod5PhysicalChartNativeBlock C i k (C.chart i p)=1 at L
    change c30rTod5PhysicalChartNativeBlock C i k (C.chart i p)*
      c30rTod5PhysicalChartNativeBlock C k i (C.chart k p)=1 at R
    change IsUnit (c30rTod5PhysicalChartNativeBlock C i k (C.chart i p)).det at D
    rw [yi] at L R D
    have pD : P.det≠0 := D.ne_zero
    let J : SpaceTimeModel≃L[ℝ]SpaceTimeModel :=
      { toLinearEquiv := { (c30rTod5WrittenFourMap P).toLinearMap with
          invFun := c30rTod5WrittenFourMap Q
          left_inv := c30rTod5_true_frame_change_inverse P Q L
          right_inv := c30rTod5_true_frame_change_inverse Q P R }
        continuous_toFun := (c30rTod5WrittenFourMap P).continuous
        continuous_invFun := (c30rTod5WrittenFourMap Q).continuous }
    obtain ⟨detNeg,sym,F,HF⟩ := W.frame j _ _ hs hj
    let T := P.transpose*W.g j s (C.trueTransition i k y)*P
    have te : T=P.transpose*G*P := by dsimp only [T,G]; rw [ry]
    change T.det<0 ∧ T.transpose=T ∧ ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,actualFillingPair4 T u v=graphMinkowskiPair (L u) (L v)
    rw [te]
    refine ⟨?_,?_,J.trans F,?_⟩
    · have E : (P.transpose*G*P).det=P.det^2*G.det := by
        rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
        ring
      rw [E]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero pD) detNeg
    · rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]
    · intro u v
      rw [actualFilling_matrix_pair_same_congruence,HF]
      rfl
  original_temporal j i y hy H := by
    let p := (C.chart i).symm y
    let k := W.home j
    have yi : C.chart i p=y := (C.chart i).right_inv hy
    have ry : C.trueTransition i k y=C.chart k p := by
      simpa only [yi] using (C.true_transition_reads_the_same_point i k p ((C.chart i).symm.map_source hy)
        (W.atHome j H)).2
    let J := actualSpatialJacobian (C.trueTransition i k) y
    let G := W.g j 1 (C.chart k p)
    let A := actualFillingStationaryBlock J
    have P : IsUnit A.det := by
      have X := (C.true_stationary_overlap_blocks i k i p ((C.chart i).symm.map_source hy)
        (W.atHome j H) ((C.chart i).symm.map_source hy)).2.2.2
      change IsUnit (actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i k) (C.chart i p))).det at X
      rwa [yi] at X
    have gd : G.det≠0 := by
      intro h
      have V : (G⁻¹) 0 0<0 := W.originalTime j p H
      rw [Matrix.nonsing_inv_apply_not_isUnit G (fun U=>U.ne_zero h)] at V
      simpa using V
    change ((A.transpose*W.g j 1 (C.trueTransition i k y)*A)⁻¹) 0 0<0
    rw [ry]
    have dd : (A.transpose*G*A).det≠0 := by
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero P.ne_zero gd) P.ne_zero
    rw [(actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
      J (A.transpose*G*A) G dd gd rfl).1]
    exact W.originalTime j p H
  actual_overlap j k s i i' x hs H K XX := by
    let b := W.home j
    let c := W.home k
    let B (i k : I) := c30rTod5PhysicalChartNativeBlock C i k (C.chart i x)
    have read (u v : I) (U : x∈(C.chart u).source) (V : x∈(C.chart v).source) :
        C.trueTransition u v (C.chart u x)=C.chart v x :=
      (C.true_transition_reads_the_same_point u v x U V).2
    have comp (u v w : I) (U : x∈(C.chart u).source) (V : x∈(C.chart v).source)
        (W : x∈(C.chart w).source) : B u w=B v w*B u v :=
      (C.true_stationary_overlap_blocks u v w x U V W).1
    have ab := comp i b c XX.1 (W.atHome j H) (W.atHome k K)
    have ac := comp i i' c XX.1 XX.2 (W.atHome k K)
    have glue := W.genuineOverlap j k s x hs H K
    change (B i b).transpose*W.g j s (C.trueTransition i b (C.chart i x))*B i b=
      (B i i').transpose*((B i' c).transpose*W.g k s (C.trueTransition i' c (C.chart i' x))*B i' c)*B i i'
    rw [read i b XX.1 (W.atHome j H),read i' c XX.2 (W.atHome k K)]
    change W.g j s (C.chart b x)=(B b c).transpose*W.g k s (C.chart c x)*B b c at glue
    let G := W.g k s (C.chart c x)
    rw [glue]
    change (B i b).transpose*((B b c).transpose*G*B b c)*B i b=
      (B i i').transpose*((B i' c).transpose*G*B i' c)*B i i'
    calc
      _ = (B b c*B i b).transpose*G*(B b c*B i b) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = (B i c).transpose*G*B i c := by rw [←ab]
      _ = _ := by rw [ac,Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  exact_same_side j k s i y hs Y H K := by
    let p := (C.chart i).symm y
    let B (i k : I) := c30rTod5PhysicalChartNativeBlock C i k (C.chart i p)
    let b := W.home j
    let c := W.home k
    have hi : p∈(C.chart i).source := (C.chart i).symm.map_source Y
    have yi : C.chart i p=y := (C.chart i).right_inv Y
    have rb : C.trueTransition i b y=C.chart b p := by
      simpa only [yi] using (C.true_transition_reads_the_same_point i b p hi (W.atHome j H)).2
    have rc : C.trueTransition i c y=C.chart c p := by
      simpa only [yi] using (C.true_transition_reads_the_same_point i c p hi (W.atHome k K)).2
    have glue := W.genuineOverlap j k s p hs H K
    have comp : B i c=B b c*B i b := (C.true_stationary_overlap_blocks i b c p hi (W.atHome j H) (W.atHome k K)).1
    change (c30rTod5PhysicalChartNativeBlock C i b y).transpose*W.g j s (C.trueTransition i b y)*
      c30rTod5PhysicalChartNativeBlock C i b y=
      (c30rTod5PhysicalChartNativeBlock C i c y).transpose*W.g k s (C.trueTransition i c y)*
        c30rTod5PhysicalChartNativeBlock C i c y
    rw [rb,rc,←yi]
    change (B i b).transpose*W.g j s (C.chart b p)*B i b=
      (B i c).transpose*W.g k s (C.chart c p)*B i c
    change W.g j s (C.chart b p)=(B b c).transpose*W.g k s (C.chart c p)*B b c at glue
    rw [glue,comp,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualSignedPhysicalSeedCharts.wholeGenuineFamily
