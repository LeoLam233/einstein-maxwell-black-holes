import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import integration_tod3.PairedFluxActualSlot

/-! The inward switch scalar is not an independent face extension. Its
real denominator is read from the genuine signed Ernst scalar. Positivity
of Re U on the actual finite foot keeps both divisions regular locally;
the same signed Gauss lapse then gives exactly the switch on the true
positive side and its zero trace at the original seam. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Tod4 Recovery SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem the_same_signed_ernst_and_gauss_lapse_supply_the_true_finite_switch_with_its_zero_trace_without_any_replica_potential
    (O : Set SpaceModel) (Oo : IsOpen O) (x₀ : SpaceModel) (xO : x₀∈O)
    (Er : SpaceModel→ℂ) (n : SpaceModel→ℝ)
    (ar : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).re) O)
    (bi : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).im) O)
    (ns : ContDiffOn ℝ ∞ n O) (anchor : 0<((1-Er x₀)/2).re) :
    ∃ (W : Set SpaceModel) (t₀ : SpaceModel→ℝ),IsOpen W ∧ x₀∈W ∧ W⊆O ∧
      ContDiffOn ℝ ∞ t₀ W ∧
      (∀y∈W, ((1-Er y)/2 : ℂ)≠0 ∧
        1< -(knActualReducedErnstValueAt (Er y)).re+2) ∧
      (∀y∈W, t₀ y=(4/5:ℝ)*(n y/(-(knActualReducedErnstValueAt (Er y)).re+2))) ∧
      (∀y∈W,n y=0→t₀ y=0) ∧
      ∀y∈W,∀ S:ActualPairSlot,S.n=n y→S.p= -(knActualReducedErnstValueAt (Er y)).re→t₀ y=S.t := by
  let u := fun y=> (1-Er y)/2
  let a := fun y=>(u y).re
  let b := fun y=>(u y).im
  let W := O∩a ⁻¹' Ioi (0:ℝ)
  let d := fun y=>a y*a y+b y*b y
  let p := fun y=>a y/d y-1
  let t₀ := fun y=>(4/5:ℝ)*(n y/(p y+2))
  have wo : IsOpen W := ar.continuousOn.isOpen_inter_preimage Oo isOpen_Ioi
  have xw : x₀∈W := ⟨xO,anchor⟩
  have sub : W⊆O := inter_subset_left
  have apos (y : SpaceModel) (hy : y∈W) : 0<a y := hy.2
  have dn (y : SpaceModel) (hy : y∈W) : 0<d y :=
    add_pos_of_pos_of_nonneg (mul_pos (apos y hy) (apos y hy)) (mul_self_nonneg (b y))
  have pp (y : SpaceModel) (hy : y∈W) : 1<p y+2 := by
    change 1<a y/d y-1+2
    linarith only [div_pos (apos y hy) (dn y hy)]
  have un (y : SpaceModel) (hy : y∈W) : u y≠0 := by
    intro eq
    have z := congrArg Complex.re eq
    exact (apos y hy).ne' z
  have pread (y : SpaceModel) (hy : y∈W) : p y= -(knActualReducedErnstValueAt (Er y)).re := by
    let f : SpaceTimeModel→ℂ := fun _=>Er y
    let r := knActualOriginalReducedSecondPotential f 0
    have exactU :=
      kn_actual_the_original_registered_second_potential_fixes_the_Ernst_denominator_from_its_REAL_signed_components
        f 0 (un y hy)
    change u y=(Complex.mk (1+(-r.re)) (-r.im))⁻¹ at exactU
    have invU : (u y)⁻¹=Complex.mk (1+(-r.re)) (-r.im) := by rw [exactU,inv_inv]
    have real := congrArg Complex.re invU
    change ((u y)⁻¹).re=1+(-r.re) at real
    rw [Complex.inv_re,Complex.normSq_apply] at real
    change a y/d y=1+(-r.re) at real
    change a y/d y-1= -r.re
    linarith only [real]
  have ds : ContDiffOn ℝ ∞ d W :=
    ((ar.mono sub).mul (ar.mono sub)).add ((bi.mono sub).mul (bi.mono sub))
  have ps : ContDiffOn ℝ ∞ p W :=
    ((ar.mono sub).div ds (fun y hy=>(dn y hy).ne')).sub contDiffOn_const
  have tS : ContDiffOn ℝ ∞ t₀ W :=
    contDiffOn_const.mul ((ns.mono sub).div (ps.add contDiffOn_const)
      (fun y hy=>(zero_lt_one.trans (pp y hy)).ne'))
  refine ⟨W,t₀,wo,xw,sub,tS,?_ ,?_ ,?_ ,?_⟩
  · intro y hy
    exact ⟨un y hy,pread y hy ▸ pp y hy⟩
  · intro y hy
    change (4/5:ℝ)*(n y/(p y+2))=_
    rw [pread y hy]
  · intro y _ zero
    change (4/5:ℝ)*(n y/(p y+2))=0
    rw [zero,zero_div,mul_zero]
  · intro y hy S nn sp
    change (4/5:ℝ)*(n y/(p y+2))=(4/5:ℝ)*(S.n*(S.p+2)⁻¹)
    simp only [nn,pread y hy,sp,div_eq_mul_inv]

#print axioms the_same_signed_ernst_and_gauss_lapse_supply_the_true_finite_switch_with_its_zero_trace_without_any_replica_potential
end
end EMClassification.Tod3.C30RSeatFlux
