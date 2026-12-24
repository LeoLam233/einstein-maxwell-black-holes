import C30RLead14PhysicalContinuationSeed

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

def C30RLead14ActualStationaryChartRoom (A : ActualSpatialMetricAtlas B) (p : B) :
    Set (ℝ×SpaceTimeModel) :=
  {z | (actualAxisRepack z.2).2∈(A.chart p).target}

theorem c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b)) (p : B) :
    let U := C30RLead14ActualStationaryChartRoom A p
    let G := fun s=>D.metricAt s p
    IsOpen U ∧ (∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U) ∧
    (∀ z∈U,(G z.1 z.2).det<0) ∧ (∀ z∈U,(G z.1 z.2).transpose=G z.1 z.2) ∧
    (∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (J a) (J b)) := by
  intro U G
  let X : (ℝ×SpaceTimeModel)→SpaceModel := fun z=>(actualAxisRepack z.2).2
  have xC : ContDiff ℝ ∞ X := contDiff_snd.comp (actualAxisRepack.contDiff.comp contDiff_snd)
  have XU : MapsTo X U (A.chart p).target := fun _ Y=>Y
  have Uo : IsOpen U := (A.chart p).open_target.preimage xC.continuous
  let a := actualFillingADMTimeCovector
  let Z := fun z : ℝ×SpaceTimeModel=>D.shift p (X z)
  let m := fun z : ℝ×SpaceTimeModel=>D.metric p (X z)
  let T := fun z : ℝ×SpaceTimeModel=>fun i=>z.1*actualFillingADMSpatialShift (Z z) i
  let R := fun z : ℝ×SpaceTimeModel=>actualFillingADMShear (Z z) z.1
  have Tc (i : Ix4) : ContDiffOn ℝ ∞ (fun z=>T z i) U := by
    cases i using Fin.cases with
    | zero =>
      change ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>z.1*0) U
      exact contDiff_fst.contDiffOn.mul contDiffOn_const
    | succ j =>
      change ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>z.1*D.shift p (X z) j) U
      exact contDiff_fst.contDiffOn.mul ((D.smoothShift p j).comp xC.contDiffOn XU)
  have eq (i j : Ix4) : (fun z=>R z i j)=(fun z=>(1:Matrix Ix4 Ix4 ℝ) i j+T z i*a j) := by
    funext z
    simp [R,actualFillingADMShear,actualRankA,a,T,rankTerm_slot]
  have Rc (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>R z i j) U := by
    rw [eq]
    exact contDiffOn_const.add ((Tc i).mul contDiffOn_const)
  have mc (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>m z i j) U :=
    (D.smoothMetric p i j).comp xC.contDiffOn XU
  have E (z : ℝ×SpaceTimeModel) : G z.1 z.2=(R z).transpose*m z*R z := by
    change ((1:ℝ) • ((R z).transpose*m z*R z))=(R z).transpose*m z*R z
    exact one_smul _ _
  have gc (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z.1 z.2 i j) U := by
    have prod (i k : Ix4) : ContDiffOn ℝ ∞ (fun z=>((R z).transpose*m z) i k) U := by
      change ContDiffOn ℝ ∞ (fun z=>∑ l : Ix4,R z l i*m z l k) U
      exact actualGraph_smooth_sum_of_native_coefficients_on_exact_room U Finset.univ _
        (fun l _=>(Rc l i).mul (mc l k))
    have e : (fun z=>G z.1 z.2 i j)=fun z=>∑ l : Ix4,((R z).transpose*m z) i l*R z l j := by
      funext z
      rw [E]
      rfl
    rw [e]
    exact actualGraph_smooth_sum_of_native_coefficients_on_exact_room U Finset.univ _
      (fun l _=>(prod i l).mul (Rc l j))
  have A' (z : ℝ×SpaceTimeModel) : G z.1 z.2=G z.1 (actualFillingNativeADMRead p (X z)) := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,X,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨Uo,gc,?_,?_,?_⟩
  · intro z Y
    rw [A' z]
    exact (actualFilling_native_ADM_metric_same_negative_and_symmetric D z.1 p (X z) (XU Y)).1
  · intro z Y
    rw [E,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p (X z) (XU Y)]
    rw [Matrix.mul_assoc]
  · intro z Y
    rw [A' z]
    exact Lor z.1 p (X z) (XU Y)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms
