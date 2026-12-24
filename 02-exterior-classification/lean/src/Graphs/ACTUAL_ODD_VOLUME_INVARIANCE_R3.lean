import TOD4_GRAPH_ACTUAL_ODD_REFLECTED_JET_SOURCE
import TOD4_GRAPH_MEAN_CURVATURE_R8
import integration_tod3.StationaryActualTimeChartBasis

/-! The original graph-volume Lagrangian ρ√P is invariant
under the physical face reflection, as is its exact
timelike conormal squared norm. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open Tod3.ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceJetSpacetime (J : ActualGraphFullJet) : SpaceTimeModel :=
  actualAxisRepack.symm (J.2.1,J.1)

def actualGraphFaceSpacetimeSign (a : Ix4) : ℝ :=
  Fin.cases (-1) actualGraphFaceSign a

def actualGraphFaceJetPressure (G : Cov2) (J : ActualGraphFullJet) : ℝ :=
  stationaryGraphPressure G (fun _ i=>J.2.2 i) (actualGraphFaceJetSpacetime J)

def actualGraphFaceJetLagrangian (G : Cov2) (J : ActualGraphFullJet) : ℝ :=
  chartVolumeDensity G (actualGraphFaceJetSpacetime J)*Real.sqrt (actualGraphFaceJetPressure G J)

theorem actualGraphFaceJetPressure_is_signed_invariant
    (G : Cov2) (J : ActualGraphFullJet)
    (s : ∀ a b,((G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J)))⁻¹) a b=
      actualGraphFaceSpacetimeSign a*actualGraphFaceSpacetimeSign b*((G (actualGraphFaceJetSpacetime J))⁻¹) a b) :
    actualGraphFaceJetPressure G (actualGraphFaceJetReflect J)=actualGraphFaceJetPressure G J := by
  let Q : Matrix Ix4 Ix4 ℝ := (G (actualGraphFaceJetSpacetime J))⁻¹
  have sign₀ : actualGraphFaceSpacetimeSign 0= -1 := rfl
  have sign₁ (j : Ix3) : actualGraphFaceSpacetimeSign j.succ=actualGraphFaceSign j := rfl
  have jP (j : Ix3) : (actualGraphFaceJetReflect J).2.2 j=(-actualGraphFaceSign j)*J.2.2 j := by
    change -actualGraphFaceReflect J.2.2 j=_
    rw [actualGraphFaceReflect_slot,neg_mul]
  unfold actualGraphFaceJetPressure stationaryGraphPressure
  dsimp only
  simp_rw [s,sign₀,sign₁,jP]
  change 0-(-1*(-1)*Q 0 0)+2*(∑ i : Ix3,-1*actualGraphFaceSign i*Q 0 i.succ*
    (-actualGraphFaceSign i*J.2.2 i))-
    (∑ i : Ix3,∑ j : Ix3,actualGraphFaceSign i*actualGraphFaceSign j*Q i.succ j.succ*
      (-actualGraphFaceSign i*J.2.2 i)*(-actualGraphFaceSign j*J.2.2 j))=_
  have p (i : Ix3) : -1*actualGraphFaceSign i*Q 0 i.succ*(-actualGraphFaceSign i*J.2.2 i)=
      Q 0 i.succ*J.2.2 i := by
    calc
      _ = (actualGraphFaceSign i*actualGraphFaceSign i)*(Q 0 i.succ*J.2.2 i) := by ring
      _ = _ := by rw [actualGraphFaceReflect_sq,one_mul]
  have r (i j : Ix3) : actualGraphFaceSign i*actualGraphFaceSign j*Q i.succ j.succ*
      (-actualGraphFaceSign i*J.2.2 i)*(-actualGraphFaceSign j*J.2.2 j)=Q i.succ j.succ*J.2.2 i*J.2.2 j := by
    calc
      _ = (actualGraphFaceSign i*actualGraphFaceSign i)*(actualGraphFaceSign j*actualGraphFaceSign j)*
          (Q i.succ j.succ*J.2.2 i*J.2.2 j) := by ring
      _ = _ := by rw [actualGraphFaceReflect_sq,actualGraphFaceReflect_sq,one_mul,one_mul]
  have e₁ : (∑ i : Ix3,-1*actualGraphFaceSign i*Q 0 i.succ*
      (-actualGraphFaceSign i*J.2.2 i))=∑ i : Ix3,Q 0 i.succ*J.2.2 i :=
    Finset.sum_congr rfl (fun i _=>p i)
  have e₂ : (∑ i : Ix3,∑ j : Ix3,actualGraphFaceSign i*actualGraphFaceSign j*Q i.succ j.succ*
      (-actualGraphFaceSign i*J.2.2 i)*(-actualGraphFaceSign j*J.2.2 j))=
      ∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*J.2.2 i*J.2.2 j :=
    Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>r i j))
  rw [e₁,e₂,show -1*(-1)*Q 0 0=Q 0 0 by ring]

theorem actualGraphFaceJetLagrangian_is_signed_invariant
    (G : Cov2) (J : ActualGraphFullJet)
    (v : chartVolumeDensity G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J))=
      chartVolumeDensity G (actualGraphFaceJetSpacetime J))
    (s : ∀ a b,((G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J)))⁻¹) a b=
      actualGraphFaceSpacetimeSign a*actualGraphFaceSpacetimeSign b*((G (actualGraphFaceJetSpacetime J))⁻¹) a b) :
    actualGraphFaceJetLagrangian G (actualGraphFaceJetReflect J)=actualGraphFaceJetLagrangian G J := by
  unfold actualGraphFaceJetLagrangian
  rw [v,actualGraphFaceJetPressure_is_signed_invariant G J s]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceJetPressure_is_signed_invariant
#print axioms EMClassification.Tod4.actualGraphFaceJetLagrangian_is_signed_invariant