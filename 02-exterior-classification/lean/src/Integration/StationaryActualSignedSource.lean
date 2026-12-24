import integration_tod3.StationaryActualPolarRicciMatch
import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6

/-! Actual Hodge equations, rather than an assumed normal
component expansion, supply the common frame for C30R's two
polarized sources. The orientation sign may be either one. -/
namespace EMClassification.Tod3.StationaryTransform
open Tod4
noncomputable section

theorem actual_complexPhysicalPair_components (P : Two) :
    complexPhysicalPair (complexReMatrix P) (complexImMatrix P)=P := by
  funext i j
  apply Complex.ext <;>
    simp [complexPhysicalPair,complexReMatrix,complexImMatrix,Complex.mul_re,Complex.mul_im]

theorem actual_signed_dual_common_normal
    (g J : R4) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J) :
    ∃ K : R4, IsUnit K.det ∧ g=K.transpose*ηLorentzFour*K ∧
      ∀ P : Two,skew P →
        physicalPointDual g (complexReMatrix P) s=complexImMatrix P →
        ∃ e : Electric,P=pullActualTwo (fun a i=>(K a i:ℂ)) (selfDual e) := by
  obtain ⟨K,hK,hMetK,hOri⟩ := trueLorentz_frame_oriented g J s hs hJ hMet
  refine ⟨K,hK,hMetK,?_⟩
  intro P har hPd
  have hsk (i j : Ix) : complexReMatrix P i j= -(complexReMatrix P j i) := by
    simpa only [complexReMatrix,Matrix.of_apply,Complex.neg_re] using congrArg Complex.re (har i j)
  obtain ⟨e,he⟩ := physicalSelfDual_read_from_oriented_frame g (complexReMatrix P)
    (complexImMatrix P) K s hs hK hMetK hOri hsk hPd
  rw [actual_complexPhysicalPair_components P] at he
  exact ⟨e,he⟩

theorem actual_signed_dual_angular_Ricci
    (g J : R4) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J) (hg : IsUnit g.det)
    (P Q : Two) (B K : RInv) (b c : Ix)
    (hPs : skew P) (hQs : skew Q)
    (hP : physicalPointDual g (complexReMatrix P) s=complexImMatrix P)
    (hQ : physicalPointDual g (complexReMatrix Q) s=complexImMatrix Q)
    (readK : ∀ i j,(P i j).re=K i j) (readB : ∀ i j,B i j=2*(Q i j).re) :
    let G : RInv := fun i j=>(g⁻¹ : R4) i j;
    -(StationaryRicci.innerMixed G K B b c+StationaryRicci.innerMixed G K B c b)/2+
      StationaryRicci.fullInner G K B/4*g b c = -sourcePair G P Q b c := by
  obtain ⟨L,hL,hGL,hN⟩ := actual_signed_dual_common_normal g J s hs hJ hMet
  obtain ⟨e,he⟩ := hN P hPs hP
  obtain ⟨k,hk⟩ := hN Q hQs hQ
  exact actual_angular_Ricci_matches_polar_stress g L P Q e k B K b c hg hL hGL he hk readK readB

theorem actual_signed_dual_quadratic_source
    (g F : Cov2) (x : SpaceTimeModel) (J : R4) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g x=J.transpose*ηLorentzFour*J) (hg : IsUnit (g x).det)
    (P : Two) (hPs : skew P)
    (hP : physicalPointDual (g x) (complexReMatrix P) s=complexImMatrix P)
    (hF : F x=complexReMatrix P) (b c : Ix) :
    sourcePair (fun i j=>((g x)⁻¹ : R4) i j) P P b c=2*emStress g F x b c := by
  obtain ⟨L,hL,hGL,hN⟩ := actual_signed_dual_common_normal (g x) J s hs hJ hMet
  obtain ⟨e,he⟩ := hN P hPs hP
  exact actual_Hermitian_true_is_Maxwell g F x P L e hg hL hGL he hF b c

#print axioms actual_signed_dual_common_normal
#print axioms actual_signed_dual_angular_Ricci
#print axioms actual_signed_dual_quadratic_source
end
end EMClassification.Tod3.StationaryTransform

