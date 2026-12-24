import integration_tod3.SpinActualScalarLocalHMinusOneH1
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Production of the true nested cutoffs for the local periodic
regularization near an arbitrary point in a chosen translated
unit-cell chart. The outer cutoff stays strictly away from ALL
period seams; both used fields and coefficients are unaltered
where read. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem actual_periodInnerCell_open (T δ : ℝ) : IsOpen (periodInnerCell T δ) := by
  have h : periodInnerCell T δ=⋂ i : Fin 3,(periodCellCoord i) ⁻¹' Ioo δ (T-δ) := by
    ext x
    simp only [periodInnerCell,mem_ofPred_eq,mem_iInter,mem_preimage]
  rw [h]
  exact isOpen_iInter_of_finite (fun i=>isOpen_Ioo.preimage (periodCellCoord_continuous i))

theorem actual_periodInnerCell_in_open (δ : ℝ) (p : 0<δ) :
    periodInnerCell 1 δ⊆actualOpenUnitCube := by
  intro x hx
  have h (i : Fin 3) :=
    Ioo_subset_Ioo p.le (sub_le_self (1:ℝ) p.le) (hx i)
  exact ⟨⟨h 0,h 1⟩,h 2⟩

theorem actual_openUnitCube_inner_slack (x : CubePoint) (hx : x∈actualOpenUnitCube) :
    ∃ δ>0,δ<1 ∧ x∈periodInnerCell 1 δ := by
  have q (i : Fin 3) : periodCellCoord i x∈Ioo 0 1 := by
    fin_cases i
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2
  let m := fun i=>min (periodCellCoord i x) (1-periodCellCoord i x)
  have h (i : Fin 3) : 0<m i := lt_min (q i).1 (sub_pos.mpr (q i).2)
  let M := min (m 0) (min (m 1) (m 2))
  have M₀ : 0<M := lt_min (h 0) (lt_min (h 1) (h 2))
  have lo (i : Fin 3) : M≤m i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hi (i : Fin 3) : M≤periodCellCoord i x := (lo i).trans (min_le_left _ _)
  have hJ (i : Fin 3) : M≤1-periodCellCoord i x := (lo i).trans (min_le_right _ _)
  refine ⟨M/2,by linarith,by linarith [(q 0).2,hi 0],fun i=>⟨?_,?_⟩⟩
  · linarith [hi i]
  · linarith [hJ i]

structure ActualUnitCubeNestedCutoffs (Ω : Opens CubePoint) (x : CubePoint) where
  W : Opens CubePoint
  U : Opens CubePoint
  here : x∈U
  WΩ : (W : Set CubePoint)⊆Ω
  UW : (U : Set CubePoint)⊆W
  WQ : (W : Set CubePoint)⊆actualOpenUnitCube
  δ : ℝ
  δ₀ : 0<δ
  δ₁ : δ<1
  η : CubePoint→ℝ
  χ : CubePoint→ℝ
  hη : SmoothLocalTest Ω η
  pη : ∀ y,0≤η y
  qη : ∀ y,η y≤1
  sη : tsupport η⊆periodInnerCell 1 δ
  rη : ∀ y∈W,η y=1
  hχ : SmoothLocalTest Ω χ
  sχ : tsupport χ⊆W
  rχ : ∀ y∈U,χ y=1

theorem actual_unitCube_nested_cutoffs (Ω : Opens CubePoint) (x : CubePoint)
    (hΩ : x∈Ω) (hx : x∈actualOpenUnitCube) : Nonempty (ActualUnitCubeNestedCutoffs Ω x) := by
  obtain ⟨δ,δ₀,δ₁,hδ⟩ := actual_openUnitCube_inner_slack x hx
  have hOpen : IsOpen ((Ω : Set CubePoint)∩periodInnerCell 1 δ) :=
    Ω.isOpen.inter (actual_periodInnerCell_open 1 δ)
  obtain ⟨r,r₀,hr⟩ := Metric.isOpen_iff.mp hOpen x ⟨hΩ,hδ⟩
  let η : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let χ : ContDiffBump x := ⟨r/16,r/8,by positivity,by linarith⟩
  let W : Opens CubePoint := ⟨Metric.ball x (r/4),Metric.isOpen_ball⟩
  let U : Opens CubePoint := ⟨Metric.ball x (r/16),Metric.isOpen_ball⟩
  have wr : (W : Set CubePoint)⊆Metric.ball x r := Metric.ball_subset_ball (by linarith)
  have uw : (U : Set CubePoint)⊆W := Metric.ball_subset_ball (by linarith)
  have WΩ : (W : Set CubePoint)⊆Ω := (wr.trans hr).trans inter_subset_left
  have WQ : (W : Set CubePoint)⊆actualOpenUnitCube :=
    ((wr.trans hr).trans inter_subset_right).trans (actual_periodInnerCell_in_open δ δ₀)
  have ηS : tsupport (η : CubePoint→ℝ)⊆(Ω : Set CubePoint)∩periodInnerCell 1 δ := by
    rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [η]; linarith)).trans hr
  have χS : tsupport (χ : CubePoint→ℝ)⊆W := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [χ]; linarith)
  exact ⟨⟨W,U,Metric.mem_ball_self (by positivity),WΩ,uw,WQ,δ,δ₀,δ₁,η,χ,
    ⟨η.contDiff,η.hasCompactSupport,ηS.trans inter_subset_left⟩,(fun _=>η.nonneg),(fun _=>η.le_one),
    ηS.trans inter_subset_right,
    fun _ hy=>η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),
    ⟨χ.contDiff,χ.hasCompactSupport,χS.trans WΩ⟩,χS,
    fun _ hy=>χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)⟩⟩

theorem actual_scalar_local_HMinusOne_H1_at
    (Ω : Opens CubePoint) (x : CubePoint) (hx : x∈Ω) (hQ : x∈actualOpenUnitCube)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (u f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (uL : MemLp u 2 (cubeLebesgue.restrict Ω)) (fL : MemLp f 2 (cubeLebesgue.restrict Ω))
    (FL : ∀ i,MemLp (F i) 2 (cubeLebesgue.restrict Ω))
    (D : weakChartDivergenceEquation cubeLebesgue Ω A u f F)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v) :
    ∃ U : Opens CubePoint,x∈U ∧ (U : Set CubePoint)⊆Ω ∧ (U : Set CubePoint)⊆actualOpenUnitCube ∧
      ∃ G : Fin 3→CubePoint→ℝ,∀ i,MemLp (G i) 2 (cubeLebesgue.restrict U) ∧
        TestedWeakDerivative cubeLebesgue U (cubeCoordinate i) u (G i) := by
  obtain ⟨Q⟩ := actual_unitCube_nested_cutoffs Ω x hx hQ
  refine ⟨Q.U,Q.here,Q.UW.trans Q.WΩ,Q.UW.trans Q.WQ,?_⟩
  exact actual_scalar_local_HMinusOne_H1 Ω Q.W Q.U u f F Q.UW Q.WQ A hA sA uL fL FL D κ κ₀ ell
    Q.χ Q.η Q.hχ Q.sχ Q.rχ Q.hη Q.pη Q.qη Q.δ Q.δ₀ Q.δ₁ Q.sη Q.rη

#print axioms actual_unitCube_nested_cutoffs
#print axioms actual_scalar_local_HMinusOne_H1_at
end
end EMClassification.Tod3.SpinWeak
