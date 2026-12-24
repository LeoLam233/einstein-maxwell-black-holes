import TOD4_HORIZONTAL_CONTACT_ACTUAL_COMPACT_LOCALIZATION_R2
import TOD4_HORIZONTAL_CONTACT_ACTUAL_GENERAL_WEAK_R6

/-! The original q and its flux get a common compact representative.
The weak test is the one of the same physical metric, lapse and drift. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

structure ActualHorizontalContactWeakBall
    (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ)
    (C₀ r : ℝ) where
  v : SpaceModel→ℝ
  B : ℝ
  Lip : NNReal
  vLip : LipschitzWith Lip v
  vBounds : ∀ x,v x∈Icc 0 B
  same : ∀ x∈closedBall (0:SpaceModel) r,v=ᶠ[𝓝 x] q
  weak_test :
    ∀ (f : SpaceModel→ℝ) (D : NNReal), LipschitzWith D f → (∀ x,0≤f x) →
      tsupport f⊆closedBall (0:SpaceModel) r →
      0≤∫ x,
        (∑ i : Ix3,((∑ j : Ix3,actualContactPrincipalMatrix H ρ N x i j*
          fderiv ℝ v x (horizonWrittenBasis j))+contactCoordinateFluxDrift ρ N Z x i*v x)*
          fderiv ℝ f x (horizonWrittenBasis i))+
        (∑ i : Ix3,contactCoordinateSourceDrift H ρ v C₀ x i*
          fderiv ℝ v x (horizonWrittenBasis i))*f x

theorem actualHorizontalContact_make_same_weak_ball
    (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ)
    (C₀ r s R : ℝ) (hrs : r<s) (hs : 0<s) (hsR : s<R)
    (hq : ContDiffOn ℝ ∞ q (ball (0:SpaceModel) R))
    (hq0 : ∀ x∈ball (0:SpaceModel) R,0≤q x)
    (hF : ∀ i,ContDiffOn ℝ ∞ (fun x=>contactCoordinateFlux H ρ N q Z x i) (ball (0:SpaceModel) R))
    (hL : ContDiffOn ℝ ∞ (fun x=>∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ x i*
      fderiv ℝ q x (horizontalSpatialAxis i)) (ball (0:SpaceModel) R))
    (hRight : ∀ y∈ball (0:SpaceModel) R,
      (∑ i : Ix3,fderiv ℝ (fun z=>contactCoordinateFlux H ρ N q Z z i) y
        (horizontalSpatialAxis i))≤∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ y i*
          fderiv ℝ q y (horizontalSpatialAxis i)) :
    Nonempty (ActualHorizontalContactWeakBall H ρ N q Z C₀ r) := by
  let F := fun i x=>contactCoordinateFlux H ρ N q Z x i
  let L := fun x=>∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ x i*
    fderiv ℝ q x (horizontalSpatialAxis i)
  let K := closedBall (0:SpaceModel) r
  obtain ⟨F',L',v,hF',hL',hv,hvK,hv0,hGerm⟩ :=
    actualContact_local_flux_family r s R hrs hs hsR F L q hF hL hq hq0
  choose C hCLip using fun i=>graphActual_compactSmooth_global_lipschitz
    (F' i) ((hF' i).1.of_le (by simp)) (hF' i).2
  obtain ⟨Cv,hCv⟩ := graphActual_compactSmooth_global_lipschitz v (hv.of_le (by simp)) hvK
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport v) from hvK).exists_bound_of_continuousOn hv.continuous.continuousOn
  let B' := max 0 B
  have hVB (x : SpaceModel) : v x∈Icc 0 B' := by
    refine ⟨hv0 x,?_⟩
    by_cases h : x∈tsupport v
    · exact (le_abs_self (v x)).trans ((by simpa only [Real.norm_eq_abs] using hB x h : |v x|≤B).trans
        (le_max_right _ _))
    · rw [image_eq_zero_of_notMem_tsupport h]
      exact le_max_left _ _
  have hVeq (x : SpaceModel) (hx : x∈K) : v x=q x := (hGerm x hx).2.2.eq_of_nhds
  have hVD (x : SpaceModel) (hx : x∈K) : fderiv ℝ v x=fderiv ℝ q x :=
    (hGerm x hx).2.2.fderiv_eq
  have hCur (x : SpaceModel) (hx : x∈K) : (fun i=>F' i x)=contactCoordinateFlux H ρ N v Z x := by
    funext i
    have E : F' i x=F i x := ((hGerm x hx).1 i).eq_of_nhds
    rw [E]
    simp only [F,contactCoordinateFlux,contactCoordinateRaised,hVeq x hx,hVD x hx]
  have hS (x : SpaceModel) (hx : x∈K) :
      L' x=∑ i : Ix3,contactCoordinateSourceDrift H ρ v C₀ x i*
        fderiv ℝ v x (horizontalSpatialAxis i) := by
    rw [(hGerm x hx).2.1.eq_of_nhds]
    simp only [L,contactCoordinateSourceDrift,contactCoordinateRaised,hVD x hx]
  have hKR : K⊆ball (0:SpaceModel) R := closedBall_subset_ball (hrs.trans hsR)
  have hRD (x : SpaceModel) (hx : x∈K) :
      (∑ i : Ix3,fderiv ℝ (F' i) x (horizontalSpatialAxis i))≤L' x := by
    rw [(hGerm x hx).2.1.eq_of_nhds]
    have HE (i : Ix3) : fderiv ℝ (F' i) x=fderiv ℝ (F i) x := ((hGerm x hx).1 i).fderiv_eq
    simp_rw [HE]
    exact hRight x (hKR hx)
  refine ⟨⟨v,B',Cv,hCv,hVB,fun x hx=>(hGerm x hx).2.2,?_⟩⟩
  have h := actualHorizontal_contact_same_general_weak_test H ρ N v Z (fun x i=>F' i x) L' C₀
    K K (isCompact_closedBall _ _) Subset.rfl C hCLip (fun i=>(hF' i).2)
      (fun i=>(hF' i).1.of_le (by simp)) hL'.continuous hCur hS hRD
  exact h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContact_make_same_weak_ball