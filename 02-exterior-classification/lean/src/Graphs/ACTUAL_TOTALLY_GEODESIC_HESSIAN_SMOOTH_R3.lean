import TOD4_GRAPH_ACTUAL_FULL_HESSIAN_FIRST_JET_SMOOTH
import TOD2_WEDGE_PHYSICAL_HESSIAN
import integration_tod3.StationaryActualGenericChartMetric

/-! A totally geodesic same original graph has a first-jet
Christoffel formula for its Hessian, including for a null
graph: physical conormal annihilation, not a unit normal,
reads the true spacetime acceleration. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open EMClassification.Tod3.StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphTotallyGeodesicPoint (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (J : ActualGraphFullJet) : SpaceTimeModel := L (J.2.1,J.1)

def actualGraphTotallyGeodesicAxis (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (J : ActualGraphFullJet) (j : Ix3) : SpaceTimeModel := L (J.2.2 j,endUnitAxis j)

def actualGraphTotallyGeodesicGamma (G : Cov2) (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (i j : Ix3) (J : ActualGraphFullJet) : ℝ×SpaceModel :=
  L.symm (chartGamma G (actualGraphTotallyGeodesicPoint L J)
    (actualGraphTotallyGeodesicAxis L J i) (actualGraphTotallyGeodesicAxis L J j))

def actualGraphTotallyGeodesicJetHessian (G : Cov2) (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (i j : Ix3) (J : ActualGraphFullJet) : ℝ :=
  let V := actualGraphTotallyGeodesicGamma G L i j J
  Neg.neg (V.1 - (∑ k : Ix3,J.2.2 k * V.2 k))

theorem actualGraph_same_Hessian_in_terms_of_actual_Gamma_jet
    (G : Cov2) (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (u : SpaceModel→ℝ) (x : SpaceModel) (i j : Ix3) (hC : ContDiffAt ℝ 2 u x)
    (tan : normWedgeConormal L u x (immersionSecond G (normWedgeGraph L u) x
      (endUnitAxis i) (endUnitAxis j))=0) :
    graphCoreHessian u x i j=actualGraphTotallyGeodesicJetHessian G L i j (actualGraphFullJetDisplay u x) := by
  let J := actualGraphFullJetDisplay u x
  have jet (k : Ix3) : J.2.2 k=fderiv ℝ u x (endUnitAxis k) := by
    change fderiv ℝ u x ((EuclideanSpace.basisFun Ix3 ℝ) k)=_
    rw [←endUnitAxis_basis]
  have q (v : SpaceModel) : fderiv ℝ u x v=∑ k : Ix3,J.2.2 k*v k := by
    conv_lhs => rw [←sum_smul_endUnitAxis v,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [jet,map_smul,smul_eq_mul,mul_comm]
  have a (k : Ix3) : actualGraphTotallyGeodesicAxis L J k=normWedgeGraphTangent L u x (endUnitAxis k) := by
    unfold actualGraphTotallyGeodesicAxis normWedgeGraphTangent
    rw [jet]
  have D : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hC.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
  have g := (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)).hasFDerivAt.comp x D.hasFDerivAt
  have H : graphCoreHessian u x i j=(fderiv ℝ (fderiv ℝ u) x (endUnitAxis i)) (endUnitAxis j) :=
    congrArg (fun V : SpaceModel→L[ℝ]ℝ=>V (endUnitAxis i)) g.fderiv
  rw [H,norm_wedge_actual_hessian_from_totally_geodesic G L u x (endUnitAxis i) (endUnitAxis j) hC tan]
  unfold normWedgeConormal actualGraphTotallyGeodesicJetHessian actualGraphTotallyGeodesicGamma
  change _= -( (L.symm (chartGamma G (normWedgeGraph L u x) (actualGraphTotallyGeodesicAxis L J i)
    (actualGraphTotallyGeodesicAxis L J j))).1 -
      ∑ k : Ix3,J.2.2 k*(L.symm (chartGamma G (normWedgeGraph L u x) (actualGraphTotallyGeodesicAxis L J i)
        (actualGraphTotallyGeodesicAxis L J j))).2 k)
  rw [a,a,q]

theorem actualGraphTotallyGeodesicJetHessian_smooth
    (G : Cov2) (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (V : Set SpaceTimeModel) (vO : IsOpen V)
    (g : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) V)
    (detG : ∀ x∈V,(G x).det≠0) (i j : Ix3) :
    ContDiffOn ℝ ∞ (actualGraphTotallyGeodesicJetHessian G L i j)
      (actualGraphTotallyGeodesicPoint L ⁻¹' V) := by
  let U := actualGraphTotallyGeodesicPoint L ⁻¹' V
  have point : ContDiff ℝ ∞ (actualGraphTotallyGeodesicPoint L) :=
    L.contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)
  have p (j : Ix3) : ContDiff ℝ ∞ (fun J : ActualGraphFullJet=>J.2.2 j) :=
    ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) j).contDiff.comp
      (contDiff_snd.comp contDiff_snd))
  have axes (j : Ix3) : ContDiff ℝ ∞ (actualGraphTotallyGeodesicAxis L · j) :=
    L.contDiff.comp ((p j).prodMk contDiff_const)
  have D : ContDiffOn ℝ ∞ (fun J=>chartGamma G (actualGraphTotallyGeodesicPoint L J)) U :=
    (actual_chartGammaCLM_smooth G V vO g detG).comp point.contDiffOn (fun _ h=>h)
  have C : ContDiffOn ℝ ∞ (actualGraphTotallyGeodesicGamma G L i j) U :=
    L.symm.contDiff.contDiffOn.comp ((D.clm_apply (axes i).contDiffOn).clm_apply (axes j).contDiffOn)
      (fun _ _=>mem_univ _)
  have W (k : Ix3) : ContDiffOn ℝ ∞ (fun J=> (actualGraphTotallyGeodesicGamma G L i j J).2 k) U :=
    ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) k).contDiff.contDiffOn.comp C.snd
      (fun _ _=>mem_univ _))
  unfold actualGraphTotallyGeodesicJetHessian
  exact (C.fst.sub (ContDiffOn.sum (fun k _=>(p k).contDiffOn.mul (W k)))).neg

theorem actualGraph_same_totally_geodesic_C2_graph_is_smooth
    (Ω : Opens SpaceModel) (G : Cov2) (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (V : Set SpaceTimeModel) (vO : IsOpen V)
    (g : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) V) (detG : ∀ x∈V,(G x).det≠0)
    (u : SpaceModel→ℝ) (u₂ : ContDiffOn ℝ 2 u Ω)
    (rng : MapsTo (normWedgeGraph L u) Ω V)
    (tan : ∀ x∈Ω,∀ i j,normWedgeConormal L u x (immersionSecond G (normWedgeGraph L u) x
      (endUnitAxis i) (endUnitAxis j))=0) :
    ContDiffOn ℝ ∞ u Ω :=
  actualGraph_hessian_is_same_smooth_first_jet_implies_smooth Ω u u₂ _ _
    (actualGraphTotallyGeodesicJetHessian_smooth G L V vO g detG)
    (fun _ hx=>rng hx)
    (fun x hx i j=>actualGraph_same_Hessian_in_terms_of_actual_Gamma_jet G L u x i j
      (u₂.contDiffAt (Ω.isOpen.mem_nhds hx)) (tan x hx i j))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_Hessian_in_terms_of_actual_Gamma_jet
#print axioms EMClassification.Tod4.actualGraphTotallyGeodesicJetHessian_smooth
#print axioms EMClassification.Tod4.actualGraph_same_totally_geodesic_C2_graph_is_smooth
