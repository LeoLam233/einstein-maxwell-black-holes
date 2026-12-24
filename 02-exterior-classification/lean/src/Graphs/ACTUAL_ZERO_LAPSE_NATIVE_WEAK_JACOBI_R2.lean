import TOD4_HORIZONTAL_CONTACT_SAME_WEAK_BALL
import TOD4_GRAPH_ACTUAL_LAPSE_STRICT_MAXIMUM_SOURCE_R4

/-! A genuine germ Killing-Jacobi field keeps its own induced
metric, density and zero-order coefficient in the rough tests.
Compact extensions are equal as germs on the entire receiving ball. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def actualGraphNativeJacobiCoefficient (h : SpatialCov2)
    (x : SpaceModel) (i j : Ix3) : ℝ :=
  actualHorizontalChartDensity h x*actualHorizontalInverseMetric h x i j

def actualGraphNativeJacobiFlux (h : SpatialCov2) (q : SpaceModel→ℝ)
    (x : SpaceModel) (i : Ix3) : ℝ :=
  actualHorizontalChartDensity h x*contactCoordinateRaised (actualHorizontalInverseMetric h) q x i

theorem actualGraph_true_lapse_Jacobi_densitized_on_same_induced_metric
    (h : SpatialCov2) (q c : SpaceModel→ℝ) (x : SpaceModel)
    (H : 0<(h x).det) (D : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (S : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (Z : ∀ i,DifferentiableAt ℝ (fun y=>contactCoordinateRaised (actualHorizontalInverseMetric h) q y i) x)
    (R : actualHorizontalIntrinsicLaplacian h q x=c x*q x) :
    (∑ i : Ix3,fderiv ℝ (fun y=>actualGraphNativeJacobiFlux h q y i) x
      (horizontalSpatialAxis i))=actualHorizontalChartDensity h x*(c x*q x) := by
  rw [show (∑ i : Ix3,fderiv ℝ (fun y=>actualGraphNativeJacobiFlux h q y i) x
      (horizontalSpatialAxis i))=
      actualHorizontalChartDensity h x*actualHorizontalIntrinsicLaplacian h q x from
      actualHorizontal_density_divergence_true h
        (contactCoordinateRaised (actualHorizontalInverseMetric h) q) x H D S Z,
    R]

theorem actualGraph_Jacobi_flux_written_from_same_physical_derivatives
    (h : SpatialCov2) (q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) :
    actualGraphNativeJacobiFlux h q x i=
      ∑ j : Ix3,actualGraphNativeJacobiCoefficient h x i j*
        fderiv ℝ q x (horizonWrittenBasis j) := by
  unfold actualGraphNativeJacobiFlux actualGraphNativeJacobiCoefficient contactCoordinateRaised
  simp only [Finset.mul_sum,mul_assoc,actualContact_axis_same_written_basis]

structure ActualGraphNativeJacobiWeakBall
    (h : SpatialCov2) (q c : SpaceModel→ℝ) (r : ℝ) where
  v : SpaceModel→ℝ
  B : ℝ
  C : NNReal
  vLip : LipschitzWith C v
  vBounds : ∀ x,v x∈Icc 0 B
  same : ∀ x∈closedBall (0:SpaceModel) r,v=ᶠ[𝓝 x] q
  weak :
    ∀ (f : SpaceModel→ℝ) (D : NNReal), LipschitzWith D f → (∀ x,0≤f x) →
      tsupport f⊆closedBall (0:SpaceModel) r →
      0≤∫ x,(∑ i : Ix3,(∑ j : Ix3,actualGraphNativeJacobiCoefficient h x i j*
        fderiv ℝ v x (horizonWrittenBasis j))*fderiv ℝ f x (horizonWrittenBasis i))+
          (actualHorizontalChartDensity h x*c x*v x)*f x

set_option maxHeartbeats 1900000 in
theorem actualGraph_make_Jacobi_weak_ball_with_same_native_lapse
    (h : SpatialCov2) (q c : SpaceModel→ℝ) (r s R : ℝ)
    (hrs : r<s) (hs : 0<s) (hsR : s<R)
    (qS : ContDiffOn ℝ ∞ q (ball (0:SpaceModel) R))
    (q₀ : ∀ x∈ball (0:SpaceModel) R,0≤q x)
    (hF : ∀ i,ContDiffOn ℝ ∞ (fun x=>actualGraphNativeJacobiFlux h q x i) (ball (0:SpaceModel) R))
    (hL : ContDiffOn ℝ ∞ (fun x=>actualHorizontalChartDensity h x*(c x*q x)) (ball (0:SpaceModel) R))
    (hR : ∀ x∈ball (0:SpaceModel) R,
      (∑ i : Ix3,fderiv ℝ (fun y=>actualGraphNativeJacobiFlux h q y i) x (horizontalSpatialAxis i))=
        actualHorizontalChartDensity h x*(c x*q x)) :
    Nonempty (ActualGraphNativeJacobiWeakBall h q c r) := by
  let F := fun i x=>actualGraphNativeJacobiFlux h q x i
  let L := fun x=>actualHorizontalChartDensity h x*(c x*q x)
  let K := closedBall (0:SpaceModel) r
  obtain ⟨F',L',v,hF',hL',hv,hvK,hv0,germ⟩ :=
    actualContact_local_flux_family r s R hrs hs hsR F L q hF hL qS q₀
  choose C CF using fun i=>graphActual_compactSmooth_global_lipschitz
    (F' i) ((hF' i).1.of_le (by simp)) (hF' i).2
  obtain ⟨Cv,V⟩ := graphActual_compactSmooth_global_lipschitz v (hv.of_le (by simp)) hvK
  obtain ⟨B,Bv⟩ := (show IsCompact (tsupport v) from hvK).exists_bound_of_continuousOn hv.continuous.continuousOn
  have P (x : SpaceModel) : v x∈Icc 0 (max 0 B) := by
    refine ⟨hv0 x,?_⟩
    by_cases X : x∈tsupport v
    · exact (le_abs_self (v x)).trans ((by simpa only [Real.norm_eq_abs] using Bv x X : |v x|≤B).trans
        (le_max_right _ _))
    · rw [image_eq_zero_of_notMem_tsupport X]
      exact le_max_left _ _
  have Di (x : SpaceModel) (X : x∈K) :
      (∑ i : Ix3,fderiv ℝ (F' i) x (horizontalSpatialAxis i))≤L' x := by
    rw [(germ x X).2.1.eq_of_nhds]
    have E (i : Ix3) : fderiv ℝ (F' i) x=fderiv ℝ (F i) x := ((germ x X).1 i).fderiv_eq
    simp_rw [E]
    exact (hR x (closedBall_subset_ball (hrs.trans hsR) X)).le
  refine ⟨⟨v,max 0 B,Cv,V,P,fun x X=>(germ x X).2.2,?_⟩⟩
  intro f D fLip f₀ supp
  have H := actualHorizontal_contact_rough_weak_divergence (fun x i=>F' i x) L' f horizontalSpatialAxis
    K K (isCompact_closedBall _ _) Subset.rfl C D CF (fun i=>(hF' i).2)
    (fun i=>(hF' i).1.of_le (by simp)) hL'.continuous fLip supp f₀ Di
  refine H.trans_eq ?_
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by
    by_cases X : x∈K
    · have E (i : Ix3) : F' i x=actualGraphNativeJacobiFlux h v x i := by
        rw [((germ x X).1 i).eq_of_nhds]
        simp only [F,actualGraphNativeJacobiFlux,contactCoordinateRaised,(germ x X).2.2.fderiv_eq]
      have l : L' x=actualHorizontalChartDensity h x*c x*v x := by
        rw [(germ x X).2.1.eq_of_nhds,(germ x X).2.2.eq_of_nhds]
        unfold L
        ring
      simp only [E,l,actualGraph_Jacobi_flux_written_from_same_physical_derivatives,
        actualContact_axis_same_written_basis]
    · have no : x∉tsupport f := fun F=>X (supp F)
      simp only [image_eq_zero_of_notMem_tsupport no,fderiv_of_notMem_tsupport ℝ no,
        zero_apply,mul_zero,Finset.sum_const_zero,add_zero])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_lapse_Jacobi_densitized_on_same_induced_metric
#print axioms EMClassification.Tod4.actualGraph_Jacobi_flux_written_from_same_physical_derivatives
#print axioms EMClassification.Tod4.actualGraph_make_Jacobi_weak_ball_with_same_native_lapse
