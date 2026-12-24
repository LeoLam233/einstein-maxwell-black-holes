import EINSTEIN_MAXWELL
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Real stationary slice coordinates: a genuine translation
identity on an open chart propagates to actual Fréchet
derivatives. In particular written Christoffel derivatives
in the stationary direction are zero, without treating Γ
as an independent stationary input. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Set
open scoped Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def translationInvariantOn (v : E) (f : E→F) (U : Set E) : Prop :=
  ∀ t : ℝ,∀ x∈U,x+t • v∈U→f (x+t • v)=f x

theorem actual_translationInvariant_fderiv
    (v : E) (f : E→F) (U : Set E) (hU : IsOpen U)
    (h : translationInvariantOn v f U) (hf : DifferentiableOn ℝ f U) :
    translationInvariantOn v (fderiv ℝ f) U := by
  intro t x hx hxt
  let k := fun y : E=>y+t • v
  have hk : ContinuousAt k x := (continuous_id.add continuous_const).continuousAt
  have h2 : ∀ᶠ y in 𝓝 x,k y∈U := hk.eventually (hU.mem_nhds hxt)
  have h1 : ∀ᶠ y in 𝓝 x,y∈U := hU.mem_nhds hx
  have he : (fun y=>f (k y))=ᶠ[𝓝 x] f := by
    filter_upwards [h1,h2] with y hy hy'
    exact h t y hy hy'
  have hkD : HasFDerivAt k (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).add_const (t • v)
  have H := (hf _ hxt).differentiableAt (hU.mem_nhds hxt)
  have Dh : HasFDerivAt (fun y=>f (k y)) ((fderiv ℝ f (k x)).comp (ContinuousLinearMap.id ℝ E)) x :=
    HasFDerivAt.comp (f:=k) (g:=f) x H.hasFDerivAt hkD
  have E := Dh.fderiv
  rw [he.fderiv_eq,ContinuousLinearMap.comp_id] at E
  exact E.symm

theorem actual_translationInvariant_direction_zero
    (v : E) (f : E→F) (U : Set E) (hU : IsOpen U) (h : translationInvariantOn v f U)
    (hf : DifferentiableOn ℝ f U) (x : E) (hx : x∈U) :
    fderiv ℝ f x v=0 := by
  let k := fun t : ℝ=>x+t • v
  have hk : ContinuousAt k (0:ℝ) := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hk0 : k 0=x := by simp [k]
  have hK : ∀ᶠ t in 𝓝 (0:ℝ),k t∈U := by
    rw [←hk0] at hx
    exact hk.eventually (hU.mem_nhds hx)
  have hEq : (fun t=>f (k t))=ᶠ[𝓝 (0:ℝ)] (fun _=>f x) :=
    hK.mono (fun t ht=>h t x hx ht)
  have hdK : HasDerivAt k v 0 := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ v
    have hh : HasDerivAt (fun t : ℝ=>t • v) v 0 := by
      have F : (L : ℝ→E)=(fun t=>t • v) := by
        funext t
        simp [L]
      have H := (show HasFDerivAt L L (0:ℝ) from L.hasFDerivAt).hasDerivAt
      simpa only [F,show L 1=v by simp [L]] using H
    exact hh.const_add x
  have hdF := (hf x hx).differentiableAt (hU.mem_nhds hx)
  have H : HasDerivAt (fun t=>f (k t)) (fderiv ℝ f x v) 0 :=
    hdF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hdK hk0.symm
  rw [←H.deriv,hEq.deriv_eq,deriv_const]

theorem actual_stationary_chartPartial_invariant
    (g : Cov2) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) U)
    (hD : ∀ i j,DifferentiableOn ℝ (fun y=>g y i j) U) (d i j : Ix4) :
    translationInvariantOn (eAxis 0) (fun y=>chartPartial (fun z=>g z i j) y d) U := by
  intro t x hx ht
  exact congrArg (fun C : SpaceTimeModel→L[ℝ] ℝ=>C (eAxis d))
    (actual_translationInvariant_fderiv (eAxis 0) (fun y=>g y i j) U hU (hS i j) (hD i j) t x hx ht)

theorem actual_stationary_christoffel_invariant
    (g : Cov2) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) U)
    (hD : ∀ i j,DifferentiableOn ℝ (fun y=>g y i j) U) (a i j : Ix4) :
    translationInvariantOn (eAxis 0) (fun z=>christoffel g z a i j) U := by
  intro t x hx ht
  have gEq : g (x+t • eAxis 0)=g x := by
    ext p q; exact hS p q t x hx ht
  have pEq (d p q : Ix4) :
      chartPartial (fun y=>g y p q) (x+t • eAxis 0) d=chartPartial (fun y=>g y p q) x d :=
    actual_stationary_chartPartial_invariant g U hU hS hD d p q t x hx ht
  simp only [christoffel,gEq,pEq]

theorem actual_stationary_christoffel_time_zero
    (g : Cov2) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) U)
    (hD : ∀ i j,DifferentiableOn ℝ (fun y=>g y i j) U)
    (hΓ : ∀ a i j,DifferentiableOn ℝ (fun y=>christoffel g y a i j) U)
    (x : SpaceTimeModel) (hx : x∈U) (a i j : Ix4) :
    chartPartial (fun y=>christoffel g y a i j) x 0=0 :=
  actual_translationInvariant_direction_zero _ _ U hU
    (actual_stationary_christoffel_invariant g U hU hS hD a i j) (hΓ a i j) x hx

#print axioms actual_translationInvariant_fderiv
#print axioms actual_translationInvariant_direction_zero
#print axioms actual_stationary_christoffel_time_zero
end
end EMClassification.Tod3.StationaryRicci

