import TOD4_HORIZONTAL_CONTACT_GLOBAL_FROM_PHYSICAL_CHARTS_R4
import TOD4_HORIZONTAL_CONTACT_AT_ZERO_R4
import TOD4_HORIZONTAL_CONTACT_DIVERGENCE_R3

/-! The strict local contact caller now derives the same graph's
hypothesis from the original Maxwell/Raychaudhuri identities and
the actual squared lapse gap. Coefficients are frozen only to pick
one uniform neighborhood, including the p=j=0 case. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

theorem actualHorizontalContact_local_from_same_raychaudhuri_and_Maxwell
    (h : SpatialCov2) (N m r p j b : SpaceModel→ℝ)
    (X : SpaceModel→V3) (Z : SpaceModel→Ix3→ℝ)
    (K : SpaceModel→M3) (c E B E₁ B₁ : SpaceModel→V3)
    (frame : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (R : ℝ) (hR : 0<R)
    (hh : ∀ i k,ContDiffOn ℝ ∞ (fun x=>h x i k) (ball (0:SpaceModel) R))
    (hS : ∀ x∈ball (0:SpaceModel) R,(h x).transpose=h x)
    (hDet : ∀ x∈ball (0:SpaceModel) R,0<(h x).det)
    (hN : ContDiffOn ℝ ∞ N (ball (0:SpaceModel) R))
    (hN₀ : ∀ x∈ball (0:SpaceModel) R,0<N x)
    (hm : ContDiffOn ℝ ∞ m (ball (0:SpaceModel) R)) (hm₀ : 0<m 0)
    (Zsmooth : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) (ball (0:SpaceModel) R))
    (coCont : ContinuousAt (fun x : SpaceModel=>((N x,m x,r x,p x,j x,b x,X x):ContactCoeff)) 0)
    (qr : r 0=1-(p 0^2+j 0^2)/2)
    (hNorm : sq3 (X 0)=2*m 0*r 0-(p 0^2+j 0^2)^2/4-b 0^2)
    (z₀ : m 0^2-N 0^2=0) :
    let q := fun x=>m x^2-N x^2
    let dq := fun x=>(frame x).transpose *ᵥ (fun i=>fderiv ℝ q x (horizontalSpatialAxis i))
    (∀ x∈ball (0:SpaceModel) R,0≤q x) →
    (∀ x∈ball (0:SpaceModel) R,IsUnit (frame x).det ∧ (frame x).transpose*h x*frame x=1) →
    (∀ x∈ball (0:SpaceModel) R,(K x,c x,E₁ x,B₁ x)∈contactUnknownTracefree) →
    (∀ x∈ball (0:SpaceModel) R,
      m x • c x=B x+qRaw (p x) (j x) (E₁ x) (B₁ x)) →
    (∀ x∈ball (0:SpaceModel) R,
      (2*N x)⁻¹ • dq x=r x • E x+(1+m x) • pRaw (p x) (j x) (E₁ x) (B₁ x)+
        matrixAt (K x) (X x)+b x • B x+(N x/2-(m x)^2/N x) • cross3 (X x) (c x)) →
    (∀ x∈ball (0:SpaceModel) R,
      actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q Z) x=
        -N x*contactJActual (N x) (m x) (sq3 (E₁ x)+sq3 (B₁ x)) (matrixSq (K x))
          (dot3 (X x) (cross3 (E₁ x) (B₁ x))) (c x) (E x) (B x)
          (pRaw (p x) (j x) (E₁ x) (B₁ x))) →
    ∃ r>0,EqOn q 0 (ball (0:SpaceModel) r) := by
  intro q dq hn hFrame hTr hmc hD hFlux
  have hN₁ : 0<N 0 := hN₀ 0 (mem_ball_self hR)
  have hNm : N 0=m 0 := by
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp (show N 0^2=m 0^2 by linarith only [z₀])
    exact h.resolve_right (fun he=>by linarith only [hN₁,hm₀,he])
  obtain ⟨hr,_,hMass⟩ := contact_r_pos_at_zero (p 0^2+j 0^2) (m 0) (r 0) (b 0) (X 0)
    hm₀ hNorm qr (by positivity)
  obtain ⟨ε,hε,C,_,hNear⟩ :=
    actualHorizontalContact_first_near_div_bound (m 0) (r 0) (p 0) (j 0) (b 0) (X 0) hm₀ hr qr hMass
  let coeff := fun x : SpaceModel=>((N x,m x,r x,p x,j x,b x,X x):ContactCoeff)
  have co₀ : coeff 0=(m 0,m 0,r 0,p 0,j 0,b 0,X 0) := by simp only [coeff,hNm]
  have V : ∀ᶠ x in 𝓝 (0:SpaceModel),coeff x∈ball (coeff 0) ε :=
    coCont (ball_mem_nhds _ hε)
  obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.1 V
  let T := min a R
  have hT : 0<T := lt_min ha hR
  have hSub : ball (0:SpaceModel) T⊆ball 0 R := ball_subset_ball (min_le_right a R)
  have hQ : ContDiffOn ℝ ∞ q (ball (0:SpaceModel) T) :=
    ((hm.pow 2).sub (hN.pow 2)).mono hSub
  refine actualHorizontalContact_same_physical_local_vanish h N q Z C T hT z₀
    (fun i k=>(hh i k).mono hSub) (fun x hx=>hS x (hSub hx)) (fun x hx=>hDet x (hSub hx))
    (hN.mono hSub) (fun x hx=>hN₀ x (hSub hx)) hQ
    (fun x hx=>hn x (hSub hx)) (fun i=>(Zsmooth i).mono hSub) ?_
  intro x hx
  have hxR : x∈ball (0:SpaceModel) R := hSub hx
  have hv : coeff x ∈ ball (coeff 0) ε := hA (ball_subset_ball (min_le_left a R) hx)
  rw [mem_ball,co₀] at hv
  refine ⟨frame x,(hFrame x hxR).1,(hFrame x hxR).2,?_⟩
  exact hNear (coeff x) hv (K x) (c x) (E x) (B x) (E₁ x) (B₁ x) (dq x) _
    (hTr x hxR) (hmc x hxR) (hD x hxR) (hFlux x hxR)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContact_local_from_same_raychaudhuri_and_Maxwell