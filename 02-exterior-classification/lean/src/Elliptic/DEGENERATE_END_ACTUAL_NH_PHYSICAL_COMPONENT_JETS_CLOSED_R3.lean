import TOD4_DEGENERATE_END_ACTUAL_NH_FIRST_JET_SAME_ARITHMETIC_R3

/-! From true component jets of g and F alone, produce the
actual connection jets and same signed Hodge jets required
for closedness of the electrovac field equations. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
variable {x : SpaceTimeModel}

theorem actualNH_same_metric_determinant_true_first_jet
    (g : ℕ→Cov2) (G : Cov2)
    (H : ∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>g n y i j) (fun y=>G y i j)) :
    ActualNHScalarFirstJetConvergence x (fun n y=>(g n y).det) (fun y=>(G y).det) := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply ActualNHScalarFirstJetConvergence.finSum
  intro p _
  have C := ActualNHScalarFirstJetConvergence.constant (x:=x) (((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℝ)
  exact C.mul (ActualNHScalarFirstJetConvergence.finProd Finset.univ
    (fun i n y=>g n y (p i) i) (fun i y=>G y (p i) i) (fun i _=>H (p i) i))

theorem actualNH_same_metric_inverse_true_first_jet
    (g : ℕ→Cov2) (G : Cov2)
    (H : ∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>g n y i j) (fun y=>G y i j))
    (z : ∀ n,(g n x).det≠0) (Z : (G x).det≠0) (i j : Ix4) :
    ActualNHScalarFirstJetConvergence x (fun n y=>((g n y)⁻¹) i j) (fun y=>((G y)⁻¹) i j) := by
  let u : Ix4→ℝ := Pi.single i 1
  let A : ℕ→Cov2 := fun n y=>(g n y).updateRow j u
  let B : Cov2 := fun y=>(G y).updateRow j u
  have R (a b : Ix4) :
      ActualNHScalarFirstJetConvergence x (fun n y=>A n y a b) (fun y=>B y a b) := by
    by_cases C : a=j
    · subst a
      simpa only [A,B,Matrix.updateRow_apply,ite_true] using
        ActualNHScalarFirstJetConvergence.constant (x:=x) (u b)
    · simpa only [A,B,Matrix.updateRow_apply,C,ite_false] using H a b
  have J (M : Mat) : (M⁻¹) i j=M.det⁻¹*(M.updateRow j u).det := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change M.det⁻¹*M.adjugate i j=_
    rw [Matrix.adjugate_apply]
  simp_rw [J]
  exact ((actualNH_same_metric_determinant_true_first_jet g G H).inv z Z).mul
    (actualNH_same_metric_determinant_true_first_jet A B R)

theorem actualNH_same_connection_true_first_jet_from_native_metric_two
    (g : ℕ→Cov2) (G : Cov2)
    (H : ∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>g n y i j) (fun y=>G y i j))
    (D : ∀ i j k,ActualNHScalarFirstJetConvergence x
      (fun n y=>chartPartial (fun z=>g n z i j) y k) (fun y=>chartPartial (fun z=>G z i j) y k))
    (z : ∀ n,(g n x).det≠0) (Z : (G x).det≠0) (a i j : Ix4) :
    ActualNHScalarFirstJetConvergence x (fun n y=>christoffel (g n) y a i j)
      (fun y=>christoffel G y a i j) := by
  unfold christoffel
  simp only [div_eq_mul_inv]
  apply ActualNHScalarFirstJetConvergence.mul
  · apply ActualNHScalarFirstJetConvergence.finSum
    intro b _
    exact (actualNH_same_metric_inverse_true_first_jet g G H z Z a b).mul
      (((D b j i).add (D b i j)).sub (D i j b))
  · exact ActualNHScalarFirstJetConvergence.constant _

theorem actualNH_same_Hodge_true_first_jet_from_native_pair_first
    (g F : ℕ→Cov2) (G B : Cov2)
    (H : ∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>g n y i j) (fun y=>G y i j))
    (D : ∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>F n y i j) (fun y=>B y i j))
    (z : ∀ n,(g n x).det<0) (Z : (G x).det<0) (i j : Ix4) :
    ActualNHScalarFirstJetConvergence x (fun n y=>hodgeTwo (g n) (F n) y i j)
      (fun y=>hodgeTwo G B y i j) := by
  have p : ∀ a b,ActualNHScalarFirstJetConvergence x (fun n y=>((g n y)⁻¹) a b)
      (fun y=>((G y)⁻¹) a b) :=
    actualNH_same_metric_inverse_true_first_jet g G H (fun n=>(z n).ne) Z.ne
  have r (a b : Ix4) :
      ActualNHScalarFirstJetConvergence x (fun n y=>raiseTwo (g n) (F n) y a b)
        (fun y=>raiseTwo G B y a b) := by
    unfold raiseTwo
    apply ActualNHScalarFirstJetConvergence.finSum
    intro u _
    apply ActualNHScalarFirstJetConvergence.finSum
    intro v _
    exact ((p a u).mul (p b v)).mul (D u v)
  have S := ((actualNH_same_metric_determinant_true_first_jet g G H).neg.sqrt
    (fun n=>neg_pos.mpr (z n)) (neg_pos.mpr Z)).mul (ActualNHScalarFirstJetConvergence.constant (x:=x) ((2:ℝ)⁻¹))
  unfold hodgeTwo
  simp only [div_eq_mul_inv]
  apply S.mul
  apply ActualNHScalarFirstJetConvergence.finSum
  intro a _
  apply ActualNHScalarFirstJetConvergence.finSum
  intro b _
  exact (ActualNHScalarFirstJetConvergence.constant _).mul (r a b)

theorem actualNH_same_original_electrovac_closes_from_true_metric_Faraday_component_jets
    (g F : ℕ→Cov2) (G B : Cov2)
    (H : ∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>g n y i j) (fun y=>G y i j))
    (D : ∀ i j k,ActualNHScalarFirstJetConvergence x
      (fun n y=>chartPartial (fun z=>g n z i j) y k) (fun y=>chartPartial (fun z=>G z i j) y k))
    (E : ∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>F n y i j) (fun y=>B y i j))
    (z : ∀ n,(g n x).det<0) (Z : (G x).det<0)
    (law : ∀ᶠ n in atTop,EinsteinMaxwellAt (g n) (F n) x) :
    EinsteinMaxwellAt G B x := by
  have Q := actualNH_same_metric_inverse_true_first_jet g G H (fun n=>(z n).ne) Z.ne
  have C := actualNH_same_connection_true_first_jet_from_native_metric_two g G H D (fun n=>(z n).ne) Z.ne
  have S := actualNH_same_Hodge_true_first_jet_from_native_pair_first g F G B H E z Z
  exact actualNH_same_original_Einstein_Maxwell_closes_through_physical_jet_limits g F G B x
    (fun a i j=>(C a i j).value) (fun a i j k=>(C a i j).axis k)
    (fun i j=>(H i j).value) (fun i j=>(Q i j).value) (fun i j=>(E i j).value)
    (fun i j k=>(E i j).axis k) (fun i j k=>(S i j).axis k) law

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_metric_determinant_true_first_jet
#print axioms EMClassification.Tod4.actualNH_same_metric_inverse_true_first_jet
#print axioms EMClassification.Tod4.actualNH_same_original_electrovac_closes_from_true_metric_Faraday_component_jets
