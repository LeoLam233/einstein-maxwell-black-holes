import C30RSeatHorizontalReread

namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : H.outside}

theorem ActualAffinePhysicalBox.c30rOriginalPhysicalParts
    (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H)
    (O : ∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    complexReMatrix (W.originalMaxwell x)=W.pullOriginal H.F x ∧
    complexImMatrix (W.originalMaxwell x)=W.pullOriginal (actualOrientedDual Q.o H.g H.F) x ∧
    complexReMatrix (W.originalCorrected Q.a Q.b x)=W.pullOriginal (actualPhysicalCorrectedRe H Q.o Q.a Q.b) x ∧
    complexImMatrix (W.originalCorrected Q.a Q.b x)=W.pullOriginal (actualCorrectedTwistTwo H Q.o Q.a Q.b) x := by
  refine ⟨rfl,?_,?_,?_⟩
  · ext i j
    exact W.actual_dual_in_chart Q.o O H.F x hx i j
  · ext i j
    let R := actualPhysicalCorrectedRe H Q.o Q.a Q.b
    exact (W.originalCorrected_reads_old Q.o O Q.a Q.b x hx i j).1.trans
      (congrArg (fun K : Mat=>K i j) (actual_coordinatePull_point_congr (coordTensor R p.val)
        (actualOldCorrectedRe H Q.o Q.a Q.b p.val) W.coordinates x
        (actual_originalCorrectedRe_chart H Q.o Q.a Q.b p.val _ (W.chart_original_domain hx).1))).symm
  · ext i j
    exact W.originalCorrected_im_physical Q.o O Q.a Q.b x hx i j

private theorem c30rPhysicalPairPull (P Q : Two) (J : R4)
    (r : complexReMatrix P=J.transpose*complexReMatrix Q*J)
    (h : complexImMatrix P=J.transpose*complexImMatrix Q*J) :
    P=pullActualTwo (fun a i=>(J a i:ℂ)) Q := by
  rw [←actual_complexReMatrix_pull] at r
  rw [←actual_complexImMatrix_pull] at h
  funext i j
  exact Complex.ext (congrArg (fun K : R4=>K i j) r) (congrArg (fun K : R4=>K i j) h)

/-- Both real and both imaginary physical tensors transform under the
same true change of original coordinates, with the same chosen
orientation and the same three end-normalized scalars. -/
theorem c30rSameFieldsForeignChart
    (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q) (Q : ActualNormalizedErnstPotentials H)
    (WO : ∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (VO : ∀ x∈V.dom,0<Q.o.sign q.val (V.coordinates x)*(actualChartJacobian V.coordinates x).det)
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hx : x∈W.dom) (hy : f x∈V.dom) (df : DifferentiableAt ℝ f x)
    (read : ∀ᶠ y in 𝓝 x,W.read y=V.read (f y)) :
    let J := actualChartJacobian f x
    W.metric x=J.transpose*V.metric (f x)*J ∧
    W.originalErnst Q.a Q.b Q.ψ x=V.originalErnst Q.a Q.b Q.ψ (f x) ∧
    W.originalPhi Q.a Q.b x=V.originalPhi Q.a Q.b (f x) ∧
    W.originalMaxwell x=pullActualTwo (fun a i=>(J a i:ℂ)) (V.originalMaxwell (f x)) ∧
    W.originalCorrected Q.a Q.b x=pullActualTwo (fun a i=>(J a i:ℂ)) (V.originalCorrected Q.a Q.b (f x)) := by
  intro J
  have g (A : MetricField M) : W.pullOriginal A x=J.transpose*V.pullOriginal A (f x)*J :=
    c30rRereadSameOriginalTensor W V A f x hx hy df read
  have meet : W.read x=V.read (f x) := (show W.read=ᶠ[𝓝 x](V.read ∘ f) from read).eq_of_nhds
  obtain ⟨wr,wi,hr,hi⟩ := W.c30rOriginalPhysicalParts Q WO x hx
  obtain ⟨vr,vi,kr,ki⟩ := V.c30rOriginalPhysicalParts Q VO (f x) hy
  refine ⟨g H.g,?_,?_,c30rPhysicalPairPull _ _ J ?_ ?_,c30rPhysicalPairPull _ _ J ?_ ?_⟩
  · rw [W.ernst_reads_global Q.a Q.b Q.ψ x hx,V.ernst_reads_global Q.a Q.b Q.ψ (f x) hy,meet]
  · exact congrArg (fun z : H.actualOutsideOpen=>(⟨Q.a z.val,Q.b z.val⟩:ℂ)) meet
  · rw [wr,vr]; exact g _
  · rw [wi,vi]; exact g _
  · rw [hr,kr]; exact g _
  · rw [hi,ki]; exact g _

#print axioms c30rSameFieldsForeignChart
end
end EMClassification.Tod3.ChartCovariance
