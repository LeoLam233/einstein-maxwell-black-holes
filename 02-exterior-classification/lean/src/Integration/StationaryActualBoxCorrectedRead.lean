import integration_tod3.StationaryActualBoxCorrectedField

/-! Exact same-field bridge from the corrected form appearing in the
original exterior Maxwell/Killing identity to the corrected form
produced from the affine-chart metric and scalar potentials. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def actualOldCorrectedRe (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M→ℝ) (p : M) : Cov2 :=
  let e := extChartAt STModel p
  let K := Tod4.writtenKillingTwo (coordTensor H.g p) (Tod4.writtenGenerator H.flow p)
  let F := coordTensor H.F p
  let G := coordTensor (Tod4.actualOrientedDual o H.g H.F) p
  Tod4.correctedByTwo K (Tod4.scalarCov2 (a ∘ e.symm) F) (Tod4.scalarCov2 (b ∘ e.symm) G)

def actualOldCorrectedIm (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M→ℝ) (p : M) : Cov2 :=
  let e := extChartAt STModel p
  let F := coordTensor H.F p
  let G := coordTensor (Tod4.actualOrientedDual o H.g H.F) p
  let L := coordTensor (Tod4.actualOrientedDual o H.g (actualOriginalKillingTensor H)) p
  Tod4.correctedByTwo L (Tod4.scalarCov2 (a ∘ e.symm) G) (Tod4.scalarCov2 (fun y=> -b (e.symm y)) F)

theorem ActualAffinePhysicalBox.killing_dual_reads_physical (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (x : SpaceTimeModel) (hx : x∈W.dom) (i j : Ix4) :
    hodgeTwo W.metric W.killing x i j=
      W.pullOriginal (Tod4.actualOrientedDual o H.g (actualOriginalKillingTensor H)) x i j := by
  have M : W.killing x=W.pullOriginal (actualOriginalKillingTensor H) x := by
    ext a b
    exact W.killing_reads_physical x hx a b
  exact (congrArg (fun K : Mat=>K i j) (actual_hodge_point_congr W.metric W.killing
    (W.pullOriginal (actualOriginalKillingTensor H)) x M)).trans
    (W.actual_dual_in_chart o orient (actualOriginalKillingTensor H) x hx i j)

theorem actualOldCorrectedIm_is_physical (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M→ℝ) (p : M)
    (x : SpaceTimeModel) :
    actualOldCorrectedIm H o a b p x=coordTensor (Tod4.actualCorrectedTwistTwo H o a b) p x := by
  ext i j
  simp only [actualOldCorrectedIm,Tod4.correctedByTwo,Tod4.scalarCov2,Function.comp_apply,
    Tod4.actualCorrectedTwistTwo,actualOriginalKillingTensor,coordTensor,sub_apply,smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 950000 in
theorem ActualAffinePhysicalBox.originalCorrected_reads_old (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b : M→ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) (i j : Ix4) :
    (W.originalCorrected a b x i j).re=
      actualCoordinatePull W.coordinates (actualOldCorrectedRe H o a b p.val) x i j ∧
    (W.originalCorrected a b x i j).im=
      actualCoordinatePull W.coordinates (actualOldCorrectedIm H o a b p.val) x i j := by
  let f := W.coordinates
  let e := extChartAt STModel p.val
  let F := coordTensor H.F p.val
  let G := coordTensor (Tod4.actualOrientedDual o H.g H.F) p.val
  let K := Tod4.writtenKillingTwo (coordTensor H.g p.val) (Tod4.writtenGenerator H.flow p.val)
  let L := coordTensor (Tod4.actualOrientedDual o H.g (actualOriginalKillingTensor H)) p.val
  have xRel : e.symm (f x)=(W.read x).val := e.left_inv (W.physical x hx)
  have oldK : K (f x)=coordTensor (actualOriginalKillingTensor H) p.val (f x) := by
    ext i j
    exact (Tod4.actualKillingTwo_is_exteriorOne H p.val (f x) (W.chart_original_domain hx).1 i j).symm
  have kRead : actualCoordinatePull f K x i j=W.killing x i j :=
    (congrArg (fun Z : Mat=>Z i j) (actual_coordinatePull_point_congr K _ f x oldK)).trans
      (W.killing_reads_physical x hx i j).symm
  have lRead : actualCoordinatePull f L x i j=hodgeTwo W.metric W.killing x i j :=
    (W.killing_dual_reads_physical o orient x hx i j).symm
  have gRead : actualCoordinatePull f G x i j=hodgeTwo W.metric (W.pullOriginal H.F) x i j :=
    (W.actual_dual_in_chart o orient H.F x hx i j).symm
  obtain ⟨hr,hi⟩ := W.originalCorrected_slots a b x i j
  constructor
  · rw [hr]
    unfold actualOldCorrectedRe
    rw [actual_coordinatePull_corrected K F G (a ∘ e.symm) (b ∘ e.symm) f x i j,kRead,gRead]
    change _=W.killing x i j-2*(a (e.symm (f x))*W.pullOriginal H.F x i j+
      b (e.symm (f x))*hodgeTwo W.metric (W.pullOriginal H.F) x i j)
    rw [xRel]
    rfl
  · rw [hi]
    unfold actualOldCorrectedIm
    rw [actual_coordinatePull_corrected L G F (a ∘ e.symm) (fun y=> -b (e.symm y)) f x i j,lRead,gRead]
    change _=hodgeTwo W.metric W.killing x i j-2*(a (e.symm (f x))*hodgeTwo W.metric (W.pullOriginal H.F) x i j+
      (-b (e.symm (f x)))*W.pullOriginal H.F x i j)
    rw [xRel]
    unfold ActualAffinePhysicalBox.readScalar
    ring

theorem ActualAffinePhysicalBox.originalCorrected_im_physical (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b : M→ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) (i j : Ix4) :
    (W.originalCorrected a b x i j).im=W.pullOriginal (Tod4.actualCorrectedTwistTwo H o a b) x i j :=
  ((W.originalCorrected_reads_old o orient a b x hx i j).2).trans
    (congrArg (fun K : Mat=>K i j)
      (actual_coordinatePull_point_congr _ _ _ _ (actualOldCorrectedIm_is_physical H o a b p.val (W.coordinates x))))

#print axioms ActualAffinePhysicalBox.killing_dual_reads_physical
#print axioms actualOldCorrectedIm_is_physical
#print axioms ActualAffinePhysicalBox.originalCorrected_reads_old
#print axioms ActualAffinePhysicalBox.originalCorrected_im_physical
end
end EMClassification.Tod3.ChartCovariance

