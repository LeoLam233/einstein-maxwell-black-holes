import NULL_AREA_ACTUAL_OPEN_CELL
import NULL_AREA_ACTUAL_CRITICAL_IMAGE_NULL
import NULL_AREA_ACTUAL_TERMINAL_IMAGE_NULL_R4
import TOD6_ACTUAL_BEAM_ADMITTED_COORDS
import TOD6_ACTUAL_SPHERE_LABEL_PARTITION
import TOD6_ACTUAL_LABEL_IMAGE_DISJOINT

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Every base point of the physical front in the ray region lies in
a true regular label image, an original critical image, or a finite
terminal image. The last two families are jointly null. -/
theorem actualGraphBox_regular_label_coverage {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ℕ → ActualEndUnitSphere) (C : ℕ → Set ActualEndUnitSphere)
    (hC : ∀ n, C n ⊆ (extChartAt LabelPlaneModel (a n)).source)
    (hCov : (⋃ n, C n) = univ)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {A : Set (ℝ × SpaceModel)} {W : Set M} (hW : MeasurableSet W)
    {b : SpaceModel → ℝ}
    (hBox : let e := extChartAt STModel p
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
      W ⊆ e.source ∧ W ⊆ H.rayRegion R ∧
      (∀ q ∈ A, z₀+L (J q) ∈ e.target) ∧
      (∀ q ∈ A, Φ q ∈ frontier (H.spherePast hR t) ↔ q.1 = b q.2)) :
    let e := extChartAt STModel p
    let J := fluxBoxFrame 1 (by norm_num)
    let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
    let F := fun n => nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t (a n) p z₀ L
    let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W
    let B := {y : SpaceModel | (b y,y) ∈ A ∧ Φ (b y,y) ∈ W}
    volume (B \ ⋃ n, F n '' {c ∈ D n | (fderiv ℝ (F n) c).det ≠ 0}) = 0 := by
  let e := extChartAt STModel p
  let J := fluxBoxFrame 1 (by norm_num)
  let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
  let F := fun n => nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t (a n) p z₀ L
  let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W
  let B := {y : SpaceModel | (b y,y) ∈ A ∧ Φ (b y,y) ∈ W}
  let Ec := fun n => extChartAt LabelPlaneModel (a n)
  let T := fun n => {c : SpaceModel |
    let u := rayParameterFrame.symm c
    u.2 ∈ (Ec n).target ∧ H.admittedRay x₀ hR t ((Ec n).symm u.2) u.1 ∧
    (u.1,(Ec n).symm u.2) ∉ H.openRayParameters x₀ hR t ∧
    H.sphereRayEndpoint R t (u.1,(Ec n).symm u.2) ∈ e.source}
  let E := fun n => F n '' {c ∈ D n | (fderiv ℝ (F n) c).det = 0}
  obtain ⟨hSrc,hU,hMap,hFr⟩ := hBox
  have hCt (n : ℕ) : volume (E n) = 0 := by
    apply measure_mono_null _ (H.actualBeamBox_critical_image_null (x₀:=x₀) (hR:=hR)
      (t:=t) hs (a n) p z₀ L hW hSrc)
    exact image_mono (fun _ hc => ⟨⟨hc.1.1,hc.1.2.1,hc.1.2.2.1⟩,hc.2⟩)
  have hT (n : ℕ) : volume (F n '' T n) = 0 :=
    H.actualBeamBox_terminal_image_null (x₀:=x₀) (hR:=hR) (t:=t) hs (a n) p z₀ L
  have hN : volume ((⋃ n, E n) ∪ ⋃ n, F n '' T n) = 0 :=
    measure_union_null (measure_iUnion_null hCt) (measure_iUnion_null hT)
  apply measure_mono_null _ hN
  intro y hy
  have hyW : Φ (b y,y) ∈ W := hy.1.2
  have hyFront := (hFr (b y,y) hy.1.1).2 rfl
  have hm : Φ (b y,y) ∈ H.raySheet hR t := ⟨hU hyW,hyFront⟩
  rw [← admittedRay_image_eq_raySheet (x₀:=x₀) hs] at hm
  obtain ⟨u,had,hu⟩ := hm
  have hc : u.2 ∈ ⋃ n, C n := by rw [hCov]; exact mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.mp hc
  let z := Ec n u.2
  let c := rayParameterFrame (u.1,z)
  have hs' : u.2 ∈ (Ec n).source := hC n hn
  have hz : z ∈ (Ec n).target := (Ec n).map_source hs'
  have hLab : (Ec n).symm z = u.2 := (Ec n).left_inv hs'
  have hp : rayParameterFrame.symm c = (u.1,z) := rayParameterFrame.symm_apply_apply _
  have hread : H.sphereRayEndpoint R t ((rayParameterFrame.symm c).1,
      (Ec n).symm (rayParameterFrame.symm c).2) = Φ (b y,y) := by
    rw [hp,hLab,Prod.mk.eta]
    exact hu
  have hP : F n c = y :=
    (H.actualBeamBox_hit_coords R t (a n) p z₀ L c (b y) y hread
      (hMap _ hy.1.1)).2.2
  by_cases hOpen : u ∈ H.openRayParameters x₀ hR t
  · have hD : c ∈ D n := by
      change (rayParameterFrame.symm c).2 ∈ (Ec n).target ∧
        ((rayParameterFrame.symm c).1,(Ec n).symm (rayParameterFrame.symm c).2) ∈
          H.openRayParameters x₀ hR t ∧
        H.sphereRayEndpoint R t ((rayParameterFrame.symm c).1,(Ec n).symm (rayParameterFrame.symm c).2) ∈ W ∧
        (Ec n).symm (rayParameterFrame.symm c).2 ∈ C n
      rw [hp,hLab,Prod.mk.eta]
      exact ⟨hz,hOpen,hu.symm ▸ hyW,hn⟩
    have hdet : (fderiv ℝ (F n) c).det = 0 := by
      by_contra hdet
      exact hy.2 (mem_iUnion.mpr ⟨n,⟨c,⟨hD,hdet⟩,hP⟩⟩)
    exact Or.inl (mem_iUnion.mpr ⟨n,⟨c,⟨hD,hdet⟩,hP⟩⟩)
  · have hTc : c ∈ T n := by
      change (rayParameterFrame.symm c).2 ∈ (Ec n).target ∧ _
      rw [hp,hLab,Prod.mk.eta]
      exact ⟨hz,had,hOpen,hu.symm ▸ hSrc hyW⟩
    exact Or.inr (mem_iUnion.mpr ⟨n,⟨c,hTc,hP⟩⟩)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraphBox_regular_label_coverage
