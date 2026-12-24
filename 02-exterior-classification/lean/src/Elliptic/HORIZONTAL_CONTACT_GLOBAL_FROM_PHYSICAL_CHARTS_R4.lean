import TOD4_HORIZONTAL_CONTACT_ACTUAL_STRONG_MINIMUM_R3
import TOD4_HORIZONTAL_CONTACT_CONTINUATION

/-! The local strong minimum statement on actual horizontal
charts gives the global contact dichotomy. The coordinates
still read the original q on every chart. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open scoped Topology ContDiff Matrix
noncomputable section

structure ActualPhysicalContactChart {X : Type*} [TopologicalSpace X]
    (q : X→ℝ) (p : X) where
  read : X→SpaceModel
  readContinuous : ContinuousAt read p
  center : read p=0
  U : Set X
  Uopen : IsOpen U
  memU : p∈U
  h : SpatialCov2
  N : SpaceModel→ℝ
  q₀ : SpaceModel→ℝ
  Z : SpaceModel→Ix3→ℝ
  C : ℝ
  R : ℝ
  Rpos : 0<R
  readQ : ∀ x∈U,q₀ (read x)=q x
  hSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) (ball (0:SpaceModel) R)
  hSym : ∀ x∈ball (0:SpaceModel) R,(h x).transpose=h x
  hDet : ∀ x∈ball (0:SpaceModel) R,0<(h x).det
  nSmooth : ContDiffOn ℝ ∞ N (ball (0:SpaceModel) R)
  nPos : ∀ x∈ball (0:SpaceModel) R,0<N x
  qSmooth : ContDiffOn ℝ ∞ q₀ (ball (0:SpaceModel) R)
  qNonneg : ∀ x∈ball (0:SpaceModel) R,0≤q₀ x
  zSmooth : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) (ball (0:SpaceModel) R)
  sameSource : ∀ x∈ball (0:SpaceModel) R,∃ E : Matrix Ix3 Ix3 ℝ,
    IsUnit E.det ∧ E.transpose*h x*E=1 ∧
      actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q₀ Z) x≤
        C*Tod3.PairedGeometry.sq3 (E.transpose *ᵥ (fun i=>fderiv ℝ q₀ x (horizontalSpatialAxis i)))

theorem actualHorizontal_contact_dichotomy_from_physical_charts
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (q : X→ℝ) (hC : Continuous q) (hQ : ∀ x,0≤q x)
    (hCharts : ∀ p,q p=0→Nonempty (ActualPhysicalContactChart q p)) :
    (∀ p,0<q p) ∨ ∀ p,q p=0 := by
  let Z := q⁻¹' ({0}:Set ℝ)
  have hClosed : IsClosed Z := isClosed_singleton.preimage hC
  have hOpen : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hp₀ : q p=0 := hp
    obtain ⟨P⟩ := hCharts p hp₀
    have hz : P.q₀ 0=0 := by rw [←P.center,P.readQ p P.memU,hp₀]
    obtain ⟨r,hr,H⟩ := actualHorizontalContact_same_physical_local_vanish
      P.h P.N P.q₀ P.Z P.C P.R P.Rpos hz P.hSmooth P.hSym P.hDet
      P.nSmooth P.nPos P.qSmooth P.qNonneg P.zSmooth P.sameSource
    have hRead : ∀ᶠ y in 𝓝 p,P.read y∈ball (0:SpaceModel) r :=
      P.readContinuous (show ball (0:SpaceModel) r∈𝓝 (P.read p) by rw [P.center]; exact ball_mem_nhds 0 hr)
    have hSmall := (P.Uopen.eventually_mem P.memU).and hRead
    exact hSmall.mono (fun y hy=>show q y=0 from (P.readQ y hy.1).symm.trans (H hy.2))
  rcases isClopen_iff.mp (show IsClopen Z from ⟨hClosed,hOpen⟩) with E|E
  · left
    intro x
    have hn : q x≠0 := fun e=>notMem_empty x (E ▸ (show x∈Z from e))
    exact lt_of_le_of_ne (hQ x) (Ne.symm hn)
  · right
    intro x
    have hx : x∈Z := E.symm ▸ (mem_univ x)
    exact hx

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_contact_dichotomy_from_physical_charts