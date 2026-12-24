import integration_tod3.RestActualTimelikeCoefficientDomain

/-! The true electric/magnetic algebra is smooth in its zeroth
order metric, with the original sign fixed. In particular the
coefficient functions of the quadratic PDE have no derivative of G. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

theorem restCoefficient_matrix_product
    {ι κ κ₂ : Type*} [Fintype κ]
    (A : RestMetricMatrix→Matrix ι κ ℝ) (B : RestMetricMatrix→Matrix κ κ₂ ℝ)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun G=>A G a b) restTimelikeCoefficientDomain)
    (hB : ∀ a b,ContDiffOn ℝ ∞ (fun G=>B G a b) restTimelikeCoefficientDomain)
    (i : ι) (j : κ₂) :
    ContDiffOn ℝ ∞ (fun G=>(A G*B G) i j) restTimelikeCoefficientDomain := by
  simp only [Matrix.mul_apply]
  classical
  have H (s : Finset κ) :
      ContDiffOn ℝ ∞ (fun G=>∑ k∈s,A G i k*B G k j) restTimelikeCoefficientDomain := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
    | @insert k s hn ih =>
      simp only [Finset.sum_insert hn]
      exact ((hA i k).mul (hB k j)).add ih
  exact H Finset.univ

theorem restCoefficient_orthoEM2
    (E B : RestMetricMatrix→Ix3→ℝ)
    (hE : ∀ a,ContDiffOn ℝ ∞ (fun G=>E G a) restTimelikeCoefficientDomain)
    (hB : ∀ a,ContDiffOn ℝ ∞ (fun G=>B G a) restTimelikeCoefficientDomain)
    (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun G=>orthoEM2 (E G) (B G) i j) restTimelikeCoefficientDomain := by
  fin_cases i <;> fin_cases j <;> simp [orthoEM2,hE,hB,ContDiffOn.neg,contDiffOn_const]

theorem restCoefficient_recoveredSpatial
    (s : ℝ) (e m : Ix3→ℝ) (i j : Ix3)
    (hQ : ∀ a b : Ix4,ContDiffOn ℝ ∞ (fun G : RestMetricMatrix=>(G⁻¹) a b) restTimelikeCoefficientDomain) :
    ContDiffOn ℝ ∞ (fun G=>restPhysicalRecoveredSpatial G s e m i j) restTimelikeCoefficientDomain := by
  let H := restStationarySchur
  let R (G : RestMetricMatrix) :=
    restSpatialBlock (orthoEM2 0 (fun j=>s/(Real.sqrt (-G.det))*m j))
  let E := orthoEM2 e 0
  let Q (G : RestMetricMatrix) := G⁻¹
  have hm (i : Ix3) : ContDiffOn ℝ ∞ (fun G : RestMetricMatrix=>s/(Real.sqrt (-G.det))*m i)
      restTimelikeCoefficientDomain :=
    (contDiffOn_const.div restTimelike_volume_smooth
      (fun _ hG=> (Real.sqrt_pos.2 (neg_pos.mpr hG.1)).ne')).mul contDiffOn_const
  have hr (i j : Ix3) : ContDiffOn ℝ ∞ (fun G=>R G i j) restTimelikeCoefficientDomain := by
    exact restCoefficient_orthoEM2 (fun _=>0) _ (fun _=>contDiffOn_const) hm i.succ j.succ
  have hP (a b : Ix4) :
      ContDiffOn ℝ ∞ (fun G=>(Q G*E*(Q G).transpose) a b) restTimelikeCoefficientDomain :=
    restCoefficient_matrix_product _ _ (fun i j=>restCoefficient_matrix_product Q (fun _=>E)
      hQ (fun _ _=>contDiffOn_const) i j) (fun i j=>hQ j i) a b
  have hAm (i j : Ix3) : ContDiffOn ℝ ∞
      (fun G=>(R G-restSpatialBlock (Q G*E*(Q G).transpose)) i j) restTimelikeCoefficientDomain :=
    (hr i j).sub (hP i.succ j.succ)
  exact restCoefficient_matrix_product _ _ (fun i j=>restCoefficient_matrix_product H _
    restTimelike_Schur_entry_smooth hAm i j) (fun i j=>restTimelike_Schur_entry_smooth j i) i j

theorem restCoefficient_FaradayEntry
    (s : ℝ) (a b : Ix4) (p : RestJointFirstJet) :
    ContDiffOn ℝ ∞ (fun G=>restFaradayFirstLinear G s a b p) restTimelikeCoefficientDomain := by
  change ContDiffOn ℝ ∞ (fun G=>restPhysicalRecoveredFaraday G s p.2.1 p.2.2 a b) _
  refine restCoefficient_orthoEM2 (fun _=>p.2.1) _ (fun _=>contDiffOn_const) ?_ a b
  intro i
  fin_cases i
  · exact restCoefficient_recoveredSpatial s p.2.1 p.2.2 1 2 restTimelike_inverse_entry_smooth
  · exact restCoefficient_recoveredSpatial s p.2.1 p.2.2 2 0 restTimelike_inverse_entry_smooth
  · exact restCoefficient_recoveredSpatial s p.2.1 p.2.2 0 1 restTimelike_inverse_entry_smooth

#print axioms restCoefficient_recoveredSpatial
#print axioms restCoefficient_FaradayEntry
end
end EMClassification.Tod3.RestHarmonic