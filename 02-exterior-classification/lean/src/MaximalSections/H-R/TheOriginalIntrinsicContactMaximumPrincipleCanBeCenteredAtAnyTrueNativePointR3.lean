
import TOD4_HORIZONTAL_CONTACT_FROM_SAME_PHYSICAL_IDENTITIES_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- The native coordinate translation acts on the true spatial
differential without any frame or metric changes. -/
theorem c30rTod5_translating_the_original_spatial_room_preserves_the_actual_fderiv
    (f : SpaceModel→ℝ) (x y : SpaceModel) (D : DifferentiableAt ℝ f (y+x)) :
    fderiv ℝ (fun z=>f (z+x)) y=fderiv ℝ f (y+x) := by
  have t : HasFDerivAt (fun z:SpaceModel=>z+x)
      (ContinuousLinearMap.id ℝ SpaceModel) y := (hasFDerivAt_id y).add_const x
  have e := (D.hasFDerivAt.comp y t).fderiv
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using e

private theorem c30rTod5_intrinsic_spatial_divergence_translates_in_the_same_native_axes
    (h : SpatialCov2) (V : SpaceModel→V3) (x y : SpaceModel)
    (hD : ∀ i j,DifferentiableAt ℝ (fun u=>h u i j) (y+x))
    (vD : ∀ i,DifferentiableAt ℝ (fun u=>V u i) (y+x)) :
    actualHorizontalIntrinsicDivergence (fun z=>h (z+x)) (fun z=>V (z+x)) y=
      actualHorizontalIntrinsicDivergence h V (y+x) := by
  have v (i : Ix3) : normCutSpatialPartial (fun u=>V (u+x) i) y i=
      normCutSpatialPartial (fun u=>V u i) (y+x) i :=
    congrArg (fun D:SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i))
      (c30rTod5_translating_the_original_spatial_room_preserves_the_actual_fderiv (fun u=>V u i) x y (vD i))
  have g (i j k : Ix3) : normCutSpatialPartial (fun u=>h (u+x) i j) y k=
      normCutSpatialPartial (fun u=>h u i j) (y+x) k :=
    congrArg (fun D:SpaceModel→L[ℝ]ℝ=>D (endUnitAxis k))
      (c30rTod5_translating_the_original_spatial_room_preserves_the_actual_fderiv (fun u=>h u i j) x y (hD i j))
  have c (i j k : Ix3) : normCutIntrinsicGamma (fun u=>h (u+x)) y (endUnitAxis i) (endUnitAxis j) k=
      normCutIntrinsicGamma h (y+x) (endUnitAxis i) (endUnitAxis j) k := by
    simp only [norm_original_true_spatial_Christoffel_axes,g]
  unfold actualHorizontalIntrinsicDivergence
  simp only [v,c]

/-- Recenter the same h-current on a smaller true room. Since the
coordinate translation has derivative identity and the original
connection is read from h and its true first jet, both the current
and its intrinsic divergence, not just its principal part, are
preserved. -/
theorem c30rTod5_the_same_physical_contact_current_and_divergence_survive_true_native_recentering
    (h : SpatialCov2) (N q : SpaceModel→ℝ) (Z : SpaceModel→V3)
    (c : SpaceModel) (R : ℝ)
    (hh : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) (ball c R))
    (hDet : ∀ x∈ball c R,0<(h x).det)
    (hN : ContDiffOn ℝ ∞ N (ball c R)) (hN₀ : ∀ x∈ball c R,0<N x)
    (hQ : ContDiffOn ℝ ∞ q (ball c R))
    (hZ : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) (ball c R))
    (y : SpaceModel) (hy : y∈ball (0:SpaceModel) R) :
    let h' := fun u=>h (u+c)
    let N' := fun u=>N (u+c)
    let q' := fun u=>q (u+c)
    let Z' := fun u=>Z (u+c)
    let J := actualHorizontalContactIntrinsicCurrent h N q Z
    let J' := actualHorizontalContactIntrinsicCurrent h' N' q' Z'
    (fun a=>fderiv ℝ q' y (horizontalSpatialAxis a))=
      (fun a=>fderiv ℝ q (y+c) (horizontalSpatialAxis a)) ∧
    J' y=J (y+c) ∧
    actualHorizontalIntrinsicDivergence h' J' y=actualHorizontalIntrinsicDivergence h J (y+c) := by
  intro h' N' q' Z' J J'
  let S := ball c R
  have hit (u : SpaceModel) (hu : u∈ball (0:SpaceModel) R) : u+c∈S := by
    change dist (u+c) c<R
    rw [dist_eq_norm,add_sub_cancel_right]
    simpa [mem_ball,dist_eq_norm] using hu
  have ds (u : SpaceModel) (hu : u∈ball (0:SpaceModel) R) (a : Ix3) :
      fderiv ℝ q' u (horizontalSpatialAxis a)=fderiv ℝ q (u+c) (horizontalSpatialAxis a) :=
    congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (horizontalSpatialAxis a))
      (c30rTod5_translating_the_original_spatial_room_preserves_the_actual_fderiv q c u
        ((hQ.contDiffAt (isOpen_ball.mem_nhds (hit u hu))).differentiableAt (by simp)))
  have jr (u : SpaceModel) (hu : u∈ball (0:SpaceModel) R) : J' u=J (u+c) := by
    funext i
    simp only [J,J',actualHorizontalContactIntrinsicCurrent,contactCoordinateRaised,actualHorizontalInverseMetric,
      h',N',q',Z',ds u hu]
  have Hy : ∀ᶠ u : SpaceModel in 𝓝 y,u∈ball (0:SpaceModel) R := isOpen_ball.mem_nhds hy
  have eq : J'=ᶠ[𝓝 y]fun u=>J (u+c) := Hy.mono jr
  have row (i : Ix3) :
      (fun u=>J' u i)=ᶠ[𝓝 y](fun u=>J (u+c) i) := eq.mono (fun _ a=>congrFun a i)
  have js (a : Ix3) : ContDiffOn ℝ ∞ (fun u=>J u a) S := by
    have hInv : ∀ i j,ContDiffOn ℝ ∞ (fun u=>(h u)⁻¹ i j) S :=
      actualMatrix_inverse_coefficient_contDiffOn S h hh (fun u hu=>(hDet u hu).ne')
    obtain ⟨F,_,_⟩:=actualContact_written_coefficients_smooth
      (actualHorizontalInverseMetric h) (fun _=>1) N q Z 0 S isOpen_ball hInv
      (show ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(1:ℝ)) S from contDiffOn_const)
      hN (fun u hu=>(hN₀ u hu).ne') hQ hZ
    apply (F a).congr
    intro u _
    change J u a=contactCoordinateFlux (actualHorizontalInverseMetric h) (fun _=>1) N q Z u a
    simp only [J,actualHorizontalContactIntrinsicCurrent,contactCoordinateFlux,div_eq_mul_inv,one_mul,mul_comm]
  have hj (i : Ix3) : DifferentiableAt ℝ (fun u=>J u i) (y+c) :=
    ((js i).contDiffAt (isOpen_ball.mem_nhds (hit y hy))).differentiableAt (by simp)
  have hg (i j : Ix3) : DifferentiableAt ℝ (fun u=>h u i j) (y+c) :=
    ((hh i j).contDiffAt (isOpen_ball.mem_nhds (hit y hy))).differentiableAt (by simp)
  have eqdiv : actualHorizontalIntrinsicDivergence h' J' y=
      actualHorizontalIntrinsicDivergence h' (fun u=>J (u+c)) y := by
    unfold actualHorizontalIntrinsicDivergence normCutSpatialPartial
    simp only [(row _).fderiv_eq,eq.self_of_nhds]
  exact ⟨funext (ds y hy),jr y hy,eqdiv.trans
    (c30rTod5_intrinsic_spatial_divergence_translates_in_the_same_native_axes h J c y hg hj)⟩

/-- The strict local minimum principle at any genuine native graph
point. All coefficients, including the exact weighted current and
the original gap, have simply been translated to the zero-centered
room of the existing physical contact theorem. -/
theorem c30rTod5_the_actual_contact_gap_vanishes_near_any_true_native_zero
    (h : SpatialCov2) (N m r p j b : SpaceModel→ℝ)
    (X : SpaceModel→V3) (Z : SpaceModel→V3)
    (K : SpaceModel→M3) (c E B E₁ B₁ : SpaceModel→V3)
    (F : SpaceModel→Matrix Ix3 Ix3 ℝ) (x : SpaceModel) (R : ℝ) (hR : 0<R)
    (hh : ∀ i k,ContDiffOn ℝ ∞ (fun y=>h y i k) (ball x R))
    (hS : ∀ y∈ball x R,(h y).transpose=h y)
    (hDet : ∀ y∈ball x R,0<(h y).det)
    (hN : ContDiffOn ℝ ∞ N (ball x R))
    (hN₀ : ∀ y∈ball x R,0<N y)
    (hm : ContDiffOn ℝ ∞ m (ball x R)) (hm₀ : 0<m x)
    (hZ : ∀ i,ContDiffOn ℝ ∞ (fun y=>Z y i) (ball x R))
    (coCont : ContinuousAt (fun y : SpaceModel=>((N y,m y,r y,p y,j y,b y,X y):ContactCoeff)) x)
    (qr : r x=1-(p x^2+j x^2)/2)
    (hNorm : sq3 (X x)=2*m x*r x-(p x^2+j x^2)^2/4-b x^2)
    (z₀ : m x^2-N x^2=0) :
    let q := fun y=>m y^2-N y^2
    let dq := fun y=>(F y).transpose *ᵥ (fun i=>fderiv ℝ q y (horizontalSpatialAxis i))
    (∀ y∈ball x R,0≤q y) →
    (∀ y∈ball x R,IsUnit (F y).det ∧ (F y).transpose*h y*F y=1) →
    (∀ y∈ball x R,(K y,c y,E₁ y,B₁ y)∈contactUnknownTracefree) →
    (∀ y∈ball x R,m y • c y=B y+qRaw (p y) (j y) (E₁ y) (B₁ y)) →
    (∀ y∈ball x R,(2*N y)⁻¹ • dq y=
      r y • E y+(1+m y) • pRaw (p y) (j y) (E₁ y) (B₁ y)+matrixAt (K y) (X y)+
      b y • B y+(N y/2-(m y)^2/N y) • cross3 (X y) (c y)) →
    (∀ y∈ball x R,actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q Z) y=
      -N y*contactJActual (N y) (m y) (sq3 (E₁ y)+sq3 (B₁ y)) (matrixSq (K y))
        (dot3 (X y) (cross3 (E₁ y) (B₁ y))) (c y) (E y) (B y)
        (pRaw (p y) (j y) (E₁ y) (B₁ y))) →
    ∃ ρ>0,EqOn q 0 (ball x ρ) := by
  intro q dq nq frame tr mc dr div
  let t := fun y : SpaceModel=>y+x
  have center : t 0=x := zero_add x
  have dom (ρ : ℝ) (y : SpaceModel) : y∈ball (0:SpaceModel) ρ ↔ t y∈ball x ρ := by
    change dist y 0<ρ ↔ dist (y+x) x<ρ
    rw [dist_eq_norm,dist_eq_norm,sub_zero,add_sub_cancel_right]
  have ct : ContDiff ℝ ∞ t := contDiff_id.add contDiff_const
  have by0 : MapsTo t (ball (0:SpaceModel) R) (ball x R) := fun y hy=>(dom R y).1 hy
  have h' (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h (t y) i j) (ball (0:SpaceModel) R) :=
    (hh i j).comp ct.contDiffOn by0
  have c₀ : ContinuousAt (fun y : SpaceModel=>((N (t y),m (t y),r (t y),p (t y),j (t y),b (t y),
      X (t y)):ContactCoeff)) 0 := coCont.comp_of_eq ct.continuous.continuousAt center
  have qs : ContDiffOn ℝ ∞ q (ball x R) := (hm.pow 2).sub (hN.pow 2)
  have law := actualHorizontalContact_local_from_same_raychaudhuri_and_Maxwell
    (h∘t) (N∘t) (m∘t) (r∘t) (p∘t) (j∘t) (b∘t) (X∘t) (Z∘t)
    (K∘t) (c∘t) (E∘t) (B∘t) (E₁∘t) (B₁∘t) (F∘t) R hR h'
    (fun y hy=>hS _ (by0 hy)) (fun y hy=>hDet _ (by0 hy)) (hN.comp ct.contDiffOn by0)
    (fun y hy=>hN₀ _ (by0 hy)) (hm.comp ct.contDiffOn by0)
    (by simpa only [Function.comp_apply,center] using hm₀)
    (fun i=>(hZ i).comp ct.contDiffOn by0) c₀
    (by simpa only [Function.comp_apply,center] using qr)
    (by simpa only [Function.comp_apply,center] using hNorm)
    (by simpa only [Function.comp_apply,center] using z₀)
  let qt := fun y=>q (t y)
  have priceT (y : SpaceModel) (hy : y∈ball (0:SpaceModel) R) :
      (2*N (t y))⁻¹ • ((F (t y)).transpose *ᵥ (fun i=>fderiv ℝ qt y (horizontalSpatialAxis i)))=
        r (t y) • E (t y)+(1+m (t y)) • pRaw (p (t y)) (j (t y)) (E₁ (t y)) (B₁ (t y))+
        matrixAt (K (t y)) (X (t y))+b (t y) • B (t y)+
        (N (t y)/2-(m (t y))^2/N (t y)) • cross3 (X (t y)) (c (t y)) := by
    obtain ⟨g,_,_⟩:=c30rTod5_the_same_physical_contact_current_and_divergence_survive_true_native_recentering
      h N q Z x R hh hDet hN hN₀ qs hZ y hy
    change (fun i=>fderiv ℝ qt y (horizontalSpatialAxis i))=
      (fun i=>fderiv ℝ q (t y) (horizontalSpatialAxis i)) at g
    rw [g]
    exact dr _ (by0 hy)
  have fluxT (y : SpaceModel) (hy : y∈ball (0:SpaceModel) R) :
      actualHorizontalIntrinsicDivergence (h∘t) (actualHorizontalContactIntrinsicCurrent (h∘t) (N∘t) qt (Z∘t)) y=
        -N (t y)*contactJActual (N (t y)) (m (t y)) (sq3 (E₁ (t y))+sq3 (B₁ (t y))) (matrixSq (K (t y)))
          (dot3 (X (t y)) (cross3 (E₁ (t y)) (B₁ (t y)))) (c (t y)) (E (t y)) (B (t y))
          (pRaw (p (t y)) (j (t y)) (E₁ (t y)) (B₁ (t y))) := by
    obtain ⟨_,_,rel⟩:=c30rTod5_the_same_physical_contact_current_and_divergence_survive_true_native_recentering
      h N q Z x R hh hDet hN hN₀ qs hZ y hy
    exact rel.trans (div _ (by0 hy))
  obtain ⟨ρ,hρ,U⟩:=law (fun y hy=>nq _ (by0 hy)) (fun y hy=>frame _ (by0 hy))
    (fun y hy=>tr _ (by0 hy)) (fun y hy=>mc _ (by0 hy)) priceT fluxT
  refine ⟨ρ,hρ,?_⟩
  intro y hy
  have y' : y-x∈ball (0:SpaceModel) ρ := by
    apply (dom ρ (y-x)).2
    simpa only [t,sub_add_cancel] using hy
  have b : q (t (y-x))=0 := U y'
  change q y=0
  simpa only [t,sub_add_cancel] using b

#print axioms c30rTod5_the_same_physical_contact_current_and_divergence_survive_true_native_recentering
#print axioms c30rTod5_the_actual_contact_gap_vanishes_near_any_true_native_zero
end
end EMClassification.Tod4
