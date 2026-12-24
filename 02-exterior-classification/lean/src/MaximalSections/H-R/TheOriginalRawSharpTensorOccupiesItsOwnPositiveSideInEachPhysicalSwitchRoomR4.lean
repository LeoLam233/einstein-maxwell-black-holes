import C30RTod5UnchangedPhysicalMetricOnItsActualDoubledChartOverlapsR3
import C30RTod5TheMatchedPhysicalClockPaysTheUnchangedOriginalInverseTimeSlotR6
import C30RTod5ActualOriginalSharpOpenRoomHasEveryWrittenLorentzColumn
import C30RTod5TheActualSignedEndSwitchesAndCapsGiveOnePhysicalFillingR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {J E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev C30RTod5SignedFillIndex (H : ClassificationInput (M:=M) (S:=U)) (J : Type*) :=
  ActualFillingWrittenDoubleIndex (C30RBase H) J

/-- The raw tensor on the positive distance side of an actual switch
chart. Even on the negative *copy*, this is the very same old physical
field. Only the spatial-coordinate differential changes; no change
of the matched stationary time is made. This formula is used only on
the overlap with the witnessed original, unchanged source chart. -/
def c30rTod5RawFromOneActualOriginalHome
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (C : ActualPhysicalDoubleChartCover d (C30RTod5SignedFillIndex H J) SpaceModel)
    (home : C30RTod5SignedFillIndex H J) (b : Bool) (p : C30RBase H) (s : ℝ) (y : SpaceModel) :
    Matrix Ix4 Ix4 ℝ :=
  let j : C30RTod5SignedFillIndex H J := .inl (b,p)
  let A := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition home j) y)
  A.transpose * c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (0,C.trueTransition home j y)) * A

/-- In the unchanged part of either copy and in the positive-distance
part of an actual signed switch chart, the raw g-sharp gives one
physical tensor. Additional choices of old quotient chart and of
actual native signed chart both cancel. The only hypotheses are
membership in the actual open charts and the already established
read-back of the old quotient coordinates. In particular the overlap
condition for the raw part of the physical blend is a conclusion. -/
theorem c30rTod5_the_actual_original_tensor_in_its_shell_chart_glues_independently_of_the_old_anchor
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (native : letI := H.actualOrbitChartedSpace; ∀ p x,x∈(A.core p).source→
      x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val) :
    let C := A.closedWrittenDoubleCover.repackNative L
    ∀ (i j : C30RTod5SignedFillIndex H J) (p q : C30RBase H) (b c : Bool)
        (x : ActualFillingDouble d) (s : ℝ),
      x∈(C.chart i).source→x∈(C.chart j).source→
      x∈(C.chart (.inl (b,p))).source→x∈(C.chart (.inl (c,q))).source→
      let P := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i j) (C.chart i x))
      c30rTod5RawFromOneActualOriginalHome D Q C i b p s (C.chart i x)=
        P.transpose * c30rTod5RawFromOneActualOriginalHome D Q C j c q s (C.chart j x) * P := by
  intro C i j p q b c x s I J' B E'
  let u : C30RTod5SignedFillIndex H J := .inl (b,p)
  let v : C30RTod5SignedFillIndex H J := .inl (c,q)
  let P (i j : C30RTod5SignedFillIndex H J) :=
    actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i j) (C.chart i x))
  have read (i j : C30RTod5SignedFillIndex H J) (I : x∈(C.chart i).source) (J : x∈(C.chart j).source) :
      C.trueTransition i j (C.chart i x)=C.chart j x :=
    (C.true_transition_reads_the_same_point i j x I J).2
  have comp (i j k : C30RTod5SignedFillIndex H J) (I : x∈(C.chart i).source)
      (J : x∈(C.chart j).source) (K : x∈(C.chart k).source) :
      P i k=P j k*P i j := (C.true_stationary_overlap_blocks i j k x I J K).1
  let F := c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (0,C.chart u x))
  let G := c30rGSharpFromOriginal D Q q s (actualAxisRepack.symm (0,C.chart v x))
  have FG : F=(P u v).transpose*G*P u v :=
    c30rTod5_both_literal_filling_copies_inherit_the_same_original_sharp_metric_and_its_native_stationary_cocycle
      D Q A L native p q b c x B E' s 0
  change (P i u).transpose*c30rGSharpFromOriginal D Q p s
      (actualAxisRepack.symm (0,C.trueTransition i u (C.chart i x)))*P i u=
    (P i j).transpose*((P j v).transpose*c30rGSharpFromOriginal D Q q s
      (actualAxisRepack.symm (0,C.trueTransition j v (C.chart j x)))*P j v)*P i j
  rw [read i u I B,read j v J' E']
  change (P i u).transpose*F*P i u=(P i j).transpose*((P j v).transpose*G*P j v)*P i j
  rw [FG]
  calc
    _=(P u v*P i u).transpose*G*(P u v*P i u) := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _=(P j v*P i j).transpose*G*(P j v*P i j) := by
      rw [←comp i u v I B E',←comp i j v I J' E']
    _=_ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]

/-- The very same source metric pays its inverse-time sign in the
actual signed room. This transports the physical sign between charts,
rather than demanding another lapse in each native shell. The
companion equality is literal and holds for any real parameter at
which the original raw tensor is Lorentzian; at s=1 the original
matched temporal clock pays the sign automatically. -/
theorem c30rTod5_raw_switch_keeps_the_same_measured_inverse_clock_entry
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (C : ActualPhysicalDoubleChartCover d (C30RTod5SignedFillIndex H J) SpaceModel)
    (i : C30RTod5SignedFillIndex H J) (p : C30RBase H) (b : Bool)
    (x : ActualFillingDouble d)
    (I : x∈(C.chart i).source) (O : x∈(C.chart (.inl (b,p))).source)
    (s : ℝ) :
    let z := actualAxisRepack.symm (0,C.chart (.inl (b,p)) x)
    (s,z)∈c30rTod5ActualOpenRawSharpRoom D Q p→
    ((c30rTod5RawFromOneActualOriginalHome D Q C i b p s (C.chart i x))⁻¹) 0 0=
      ((c30rGSharpFromOriginal D Q p s z)⁻¹) 0 0 := by
  intro z Z
  let j : C30RTod5SignedFillIndex H J := .inl (b,p)
  let y := C.chart i x
  let B := actualSpatialJacobian (C.trueTransition i j) y
  let P := actualFillingStationaryBlock B
  let G := c30rGSharpFromOriginal D Q p s z
  have read : C.trueTransition i j y=C.chart j x := (C.true_transition_reads_the_same_point i j x I O).2
  have actual : c30rTod5RawFromOneActualOriginalHome D Q C i b p s y=P.transpose*G*P := by
    change P.transpose*c30rGSharpFromOriginal D Q p s
      (actualAxisRepack.symm (0,C.trueTransition i j y))*P=P.transpose*G*P
    rw [read]
  have Pn : IsUnit P.det := (C.true_stationary_overlap_blocks i j i x I O I).2.2.2
  have Gn : G.det≠0 :=
    ((c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q p).2.2
      (s,z) Z).1.ne
  have N : (P.transpose*G*P).det≠0 := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero Pn.ne_zero Gn) Pn.ne_zero
  rw [actual]
  exact (actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    B (P.transpose*G*P) G N Gn rfl).1

/-- At s=1 the same raw tensor in either signed switch room reads
the inverse time-time slot of the actual original matched field. The
strict sign follows from the physical time function, not from a
separate original pressure or a timelike Killing vector. -/
theorem c30rTod5_the_old_matched_temporality_reaches_every_actual_raw_shell_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (t : M→ℝ) (tS : ContMDiffOn STModel RModel ∞ t H.outside)
    (tR : ∀ a p,t (D.product (a,p)).val=a)
    (tP : ∀ (p : H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection p.val v→
      0<actualStationaryRealTangent (mfderiv STModel RModel t p.val v))
    (C : ActualPhysicalDoubleChartCover d (C30RTod5SignedFillIndex H J) SpaceModel)
    (i : C30RTod5SignedFillIndex H J) (p : C30RBase H) (b : Bool)
    (x : ActualFillingDouble d)
    (I : x∈(C.chart i).source) (O : x∈(C.chart (.inl (b,p))).source)
    (inSource : c30rInsideSource H p (actualAxisRepack.symm (0,C.chart (.inl (b,p)) x))) :
    ((c30rTod5RawFromOneActualOriginalHome D Q C i b p 1 (C.chart i x))⁻¹) 0 0<0 := by
  let z := actualAxisRepack.symm (0,C.chart (.inl (b,p)) x)
  have A : (1,z)∈c30rTod5ActualOpenRawSharpRoom D Q p := by
    refine ⟨inSource,by norm_num,?_,?_⟩
    · simp [c30rDataDen,c30rSourceLambda]
    · simp [c30rDataRealD]
  have old : c30rGSharpFromOriginal D Q p 1 z=c30rSourceMetric D p z := by
    ext a b
    rw [c30rEveryChartReadsSameSharpGlobalTensor D Q p 1 z inSource a b,c30rSharpIdentityAtOriginalParameter]
    rfl
  rw [c30rTod5_raw_switch_keeps_the_same_measured_inverse_clock_entry D Q C i p b x I O 1 A,old]
  exact (c30rTod5_the_matched_original_temporal_clock_produces_its_own_negative_inverse_time_slot_before_any_maximal_section
    D Q t tS tR tP p z inSource).1

set_option maxHeartbeats 1800000 in
/-- The raw piece is genuinely smooth in its original parameter and
all native coordinates, also when its home is a signed end chart.
Only the actual raw Ernst chamber is used; 'closed parameter band'
is not treated as an open differentiability assumption. -/
theorem c30rTod5_the_same_original_switch_tensor_is_jointly_smooth_in_its_actual_signed_coordinates
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (C : ActualPhysicalDoubleChartCover d (C30RTod5SignedFillIndex H J) SpaceModel)
    (i : C30RTod5SignedFillIndex H J) (b : Bool) (p : C30RBase H)
    (S₀ : Set ℝ) (W : Set SpaceModel)
    (Y : W⊆C.trueTransitionDomain i (.inl (b,p)))
    (price : ∀ s∈S₀,∀ y∈W,
      (s,actualAxisRepack.symm (0,C.trueTransition i (.inl (b,p)) y))∈c30rTod5ActualOpenRawSharpRoom D Q p) :
    ∀ a b',ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>
      c30rTod5RawFromOneActualOriginalHome D Q C i b p z.1 z.2 a b') (S₀×ˢW) := by
  let j : C30RTod5SignedFillIndex H J := .inl (b,p)
  let f := C.trueTransition i j
  let P (y : SpaceModel) := actualFillingStationaryBlock (actualSpatialJacobian f y)
  let ϕ (y : SpaceModel) := actualAxisRepack.symm (0,f y)
  have sc : ContDiffOn ℝ ∞ f W := (C.true_transition_smooth i j).mono Y
  have ϕc : ContDiffOn ℝ ∞ ϕ W :=
    actualAxisRepack.symm.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_const.prodMk sc)
  let pull : ℝ×SpaceModel→ℝ×SpaceTimeModel := fun z=>(z.1,ϕ z.2)
  let raw (a b' : Ix4) : ℝ×SpaceTimeModel→ℝ := fun z=>c30rGSharpFromOriginal D Q p z.1 z.2 a b'
  let V : Set (ℝ×SpaceTimeModel) := c30rTod5ActualOpenRawSharpRoom D Q p
  let U : Set (ℝ×SpaceModel) := S₀×ˢW
  have rc : ContDiffOn ℝ ∞ pull U :=
    contDiffOn_fst.prodMk (ϕc.comp contDiffOn_snd (fun _ h=>h.2))
  have image : MapsTo pull U V := fun z h=>price z.1 h.1 z.2 h.2
  have rS (a b' : Ix4) : ContDiffOn ℝ ∞ (raw a b') V :=
    (c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q p).2.1 a b'
  have gc (a b' : Ix4) : ContDiffOn ℝ ∞ (raw a b' ∘ pull) U :=
    ContDiffOn.comp (rS a b') rc image
  have Dc : ContDiffOn ℝ ∞ (fderiv ℝ f) (C.trueTransitionDomain i j) :=
    (C.true_transition_smooth i j).fderiv_of_isOpen (C.true_transition_domain_open i j) (m:=∞) (by simp)
  have pc (a b' : Ix4) : ContDiffOn ℝ ∞ (fun y=>P y a b') W := by
    cases a using Fin.cases with
    | zero =>
      cases b' using Fin.cases with
      | zero => exact contDiffOn_const
      | succ b' => exact contDiffOn_const
    | succ a =>
      cases b' using Fin.cases with
      | zero => exact contDiffOn_const
      | succ b' =>
        change ContDiffOn ℝ ∞ (fun y=>actualSpatialTransferMatrix (fderiv ℝ f y) a b') W
        simp_rw [actual_spatial_transfer_axis]
        exact ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) a).contDiff).comp_contDiffOn
          ((Dc.mono Y).clm_apply contDiffOn_const)
  have bp (a b' : Ix4) : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>P z.2 a b') (S₀×ˢW) :=
    (pc a b').comp contDiffOn_snd (fun _ h=>h.2)
  intro a b'
  let Ge (z : ℝ×SpaceModel) (l k : Ix4) := (raw l k ∘ pull) z
  let row (k : Ix4) (z : ℝ×SpaceModel) := (∑ l : Ix4,P z.2 l a*Ge z l k)*P z.2 k b'
  have rows (k : Ix4) : ContDiffOn ℝ ∞ (row k) (S₀×ˢW) := by
    have one (l : Ix4) :
        ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>P z.2 l a*Ge z l k) (S₀×ˢW) :=
      (bp l a).mul (gc l k)
    exact (ContDiffOn.sum (fun l _=>one l)).mul (bp k b')
  have total : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>∑ k : Ix4,row k z) (S₀×ˢW) :=
    ContDiffOn.sum (fun k _=>rows k)
  refine total.congr ?_
  intro z hz
  change ((P z.2).transpose*c30rGSharpFromOriginal D Q p z.1 (ϕ z.2)*P z.2) a b'=_
  simp only [Matrix.mul_apply,Matrix.transpose_apply,row,Ge,Function.comp_apply,raw,pull]

private def c30rTod5ShellWrittenMap (A : Matrix Ix4 Ix4 ℝ) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  (show SpaceTimeModel→ₗ[ℝ]SpaceTimeModel from
    { toFun := actualFillingHeightMatrixApply A
      map_add' := fun x y=>by
        apply PiLp.ext
        intro i
        change (A.mulVec ((fun k=>x k)+(fun k=>y k))) i=
          (A.mulVec (fun k=>x k)) i+(A.mulVec (fun k=>y k)) i
        rw [Matrix.mulVec_add,Pi.add_apply]
      map_smul' := fun c x=>by
        apply PiLp.ext
        intro i
        change (A.mulVec (c • (fun j=>x j))) i=c*(A.mulVec (fun j=>x j)) i
        rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] }).toContinuousLinearMap

private theorem c30rTod5ShellWrittenMap_left (A B : Matrix Ix4 Ix4 ℝ) (h : B*A=1) :
    LeftInverse (c30rTod5ShellWrittenMap B) (c30rTod5ShellWrittenMap A) := by
  intro u
  apply PiLp.ext
  intro k
  change (B.mulVec (A.mulVec (fun j=>u j))) k=u k
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

/-- Both the negative determinant and the full Lorentz frame come
from that same old physical smooth field in an actual switch room.
The frame is transformed by the genuine transition and its genuine
reverse, not inferred from the determinant alone. -/
theorem c30rTod5_the_actual_raw_switch_has_its_own_written_Lorentz_frame
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (C : ActualPhysicalDoubleChartCover d (C30RTod5SignedFillIndex H J) SpaceModel)
    (i : C30RTod5SignedFillIndex H J) (p : C30RBase H) (b : Bool)
    (x : ActualFillingDouble d)
    (I : x∈(C.chart i).source) (O : x∈(C.chart (.inl (b,p))).source)
    (s : ℝ) :
    let z := actualAxisRepack.symm (0,C.chart (.inl (b,p)) x)
    (s,z)∈c30rTod5ActualOpenRawSharpRoom D Q p→
    C30RTod5WrittenLorentzTensor (c30rTod5RawFromOneActualOriginalHome D Q C i b p s (C.chart i x)) := by
  intro z Z
  let j : C30RTod5SignedFillIndex H J := .inl (b,p)
  let y := C.chart i x
  let P := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i j) y)
  let B := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition j i) (C.chart j x))
  let G := c30rGSharpFromOriginal D Q p s z
  have read : C.trueTransition i j y=C.chart j x := (C.true_transition_reads_the_same_point i j x I O).2
  have actual : c30rTod5RawFromOneActualOriginalHome D Q C i b p s y=P.transpose*G*P := by
    change P.transpose*c30rGSharpFromOriginal D Q p s
      (actualAxisRepack.symm (0,C.trueTransition i j y))*P=P.transpose*G*P
    rw [read]
  obtain ⟨_,l,r,n⟩ := C.true_stationary_overlap_blocks i j i x I O I
  have Pl : B*P=1 := l
  have Pr : P*B=1 := r
  have Pn : IsUnit P.det := n
  let T : SpaceTimeModel≃L[ℝ]SpaceTimeModel :=
    { toLinearEquiv := { (c30rTod5ShellWrittenMap P).toLinearMap with
        invFun := c30rTod5ShellWrittenMap B
        left_inv := c30rTod5ShellWrittenMap_left P B Pl
        right_inv := c30rTod5ShellWrittenMap_left B P Pr }
      continuous_toFun := (c30rTod5ShellWrittenMap P).continuous
      continuous_invFun := (c30rTod5ShellWrittenMap B).continuous }
  obtain ⟨Gn,Gs,F,Fr⟩ :=
    (c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q p).2.2 (s,z) Z
  rw [actual]
  refine ⟨?_,?_,T.trans F,?_⟩
  · have hp : (P.transpose*G*P).det=P.det^2*G.det := by
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]; ring
    rw [hp]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero Pn.ne_zero) Gn
  · change (P.transpose*G*P).transpose=P.transpose*G*P
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      show G.transpose=G from Gs,Matrix.mul_assoc]
  · intro u v
    rw [actualFilling_matrix_pair_same_congruence,Fr]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_tensor_in_its_shell_chart_glues_independently_of_the_old_anchor
#print axioms EMClassification.Tod4.c30rTod5_raw_switch_keeps_the_same_measured_inverse_clock_entry
#print axioms EMClassification.Tod4.c30rTod5_the_old_matched_temporality_reaches_every_actual_raw_shell_room
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_switch_tensor_is_jointly_smooth_in_its_actual_signed_coordinates
#print axioms EMClassification.Tod4.c30rTod5_the_actual_raw_switch_has_its_own_written_Lorentz_frame
