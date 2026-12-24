import GEODESIC_FIELD_R3
import GEODESIC_ACTUAL_WRITTEN_CHRISTOFFEL_REGULARITY_R2

open Set
open scoped BigOperators ContDiff Manifold
namespace EMClassification

private theorem actualSpray_finsetSum (s : Set GeodesicState) (T : Finset Ix4)
    (f : Ix4 → GeodesicState → ℝ) (h : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => ∑ i ∈ T, f i x) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0 : ℝ)))
  | @insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem actualWrittenGeodesicField_contDiffOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g) (p : M) :
    ContDiffOn ℝ ∞ (geodesicField (coordTensor g p))
      ((Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' (extChartAt STModel p).target) := by
  let U := (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' (extChartAt STModel p).target
  let G := coordTensor g p
  let A (z : GeodesicState) (a : Ix4) : ℝ :=
    -(∑ i, ∑ j, christoffel G z.1 a i j * z.2 i * z.2 j)
  have hvel (i : Ix4) : ContDiffOn ℝ ∞ (fun z : GeodesicState => z.2 i) U := by
    let L : SpaceTimeModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix4 => ℝ) i
    exact (L.contDiff.comp contDiff_snd).contDiffOn
  have hChr (a i j : Ix4) : ContDiffOn ℝ ∞ (fun z : GeodesicState => christoffel G z.1 a i j) U :=
    (actualWrittenChristoffel_contDiffOn g hg hL p a i j).comp contDiff_fst.contDiffOn (fun _ hz => hz)
  have hA : ContDiffOn ℝ ∞ A U := by
    apply contDiffOn_pi.mpr
    intro a
    change ContDiffOn ℝ ∞ (fun z : GeodesicState =>
      -(∑ i, ∑ j, christoffel G z.1 a i j * z.2 i * z.2 j)) U
    apply ContDiffOn.neg
    apply actualSpray_finsetSum
    intro i _
    apply actualSpray_finsetSum
    intro j _
    exact ((hChr a i j).mul (hvel i)).mul (hvel j)
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Ix4 => ℝ)).symm.toContinuousLinearMap
  have hacc : ContDiffOn ℝ ∞ (fun z : GeodesicState => E (A z)) U :=
    E.contDiff.contDiffOn.comp hA (fun _ _ => mem_univ _)
  exact contDiff_snd.contDiffOn.prodMk hacc

end EMClassification
#print axioms EMClassification.actualWrittenGeodesicField_contDiffOn
