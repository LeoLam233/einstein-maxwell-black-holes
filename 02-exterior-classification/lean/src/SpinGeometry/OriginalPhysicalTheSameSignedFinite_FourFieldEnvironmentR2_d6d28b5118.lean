import C30RSeatSpin.OriginalPhysicalTheFinalSectionClockAndItsClockFreeRankMetricUseExactlyTheSameUnitNormalWithTheTrueErnstLapseFactorR2
import _native_ldh_flux_15.C30RSeatFluxFaceNormalSplitR3
import Mathlib.Topology.Order.IntermediateValue
import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteLapseAndGenuineErnstDenominatorProduceTheActualSwitchAcrossItsOriginalFaceR2

/-! A smooth unit normal in the signed finite chart belongs to the
clock-free Lorentz metric. The final section's physical normal belongs to
its clocked sharp metric. Conjugate on the genuine positive half, fix a
single time hand there, and extend the physical lapse by the true Ernst
factor q/d. No clock or spacetime event on the signed zero face is required. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Tod4 Recovery ChartCovariance StationaryRicci StationaryTransform
  SpinClifford SpinEnd PairedGeometry RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem local_same_three_columns_force_the_unit_normal_sign
    (B : ChartBilinear) (J : SpaceModel→L[ℝ]SpaceTimeModel) (n m : SpaceTimeModel)
    (un : B n n= -1) (um : B m m= -1)
    (orthN : ∀v,B n (J v)=0) (om : ∀v,B m (J v)=0)
    (pos : ∀v : SpaceModel,v≠0→0<B (J v) (J v)) : m=n ∨ m= -n := by
  obtain ⟨v,e,_⟩ := every_spacetime_vector_decomposes_into_the_regular_unit_normal_of_its_three_dimensional_positive_graph_and_a_unique_section_tangent
    B J n un orthN pos m
  let a := -(B n m)
  have e' : m=a • n+J v := e
  have vsub : J v=m-a • n := by rw [e']; abel
  have zero : B (J v) (J v)=0 := by
    calc
      _ = B (m-a • n) (J v) := congrArg (fun u=>B u (J v)) vsub
      _ = 0 := by simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,om,orthN,mul_zero,sub_self]
  have vz : v=0 := by
    by_contra h
    exact (pos v h).ne' zero
  have em : m=a • n := by simpa only [vz,map_zero,add_zero] using e'
  have sq : a^2=1 := by
    rw [em] at um
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,un] at um
    nlinarith only [um]
  have fa : (a-1)*(a+1)=0 := by nlinarith only [sq]
  obtain a₁|a₂ := mul_eq_zero.mp fa
  · exact Or.inl (by simpa only [sub_eq_zero.mp a₁,one_smul] using em)
  · have a₂' : a= -1 := by linarith only [a₂]
    exact Or.inr (by simpa only [a₂',neg_one_smul] using em)

private theorem local_one_sign_for_the_actual_nonzero_half
    (O P : Set SpaceModel) (sub : P⊆O) (pre : IsPreconnected P)
    (k N : SpaceModel→ℝ) (ls : ContDiffOn ℝ ∞ k O)
    (np : ∀x∈P,0<N x) (signed : ∀x∈P,N x=k x ∨ N x= -k x) :
    ∃ c : ℝ,∀ x∈P,c*k x=N x := by
  have nz (x : SpaceModel) (xp : x∈P) : k x≠0 := by
    intro z
    obtain a|a := signed x xp <;> linarith only [a,z,np x xp]
  have im := pre.image k (ls.continuousOn.mono sub)
  have ord := im.ordConnected
  by_cases hs : ∃ x∈P,0<k x
  · obtain ⟨z,zp,zpos⟩ := hs
    refine ⟨1,?_⟩
    intro x xp
    have xp₀ : 0<k x := by
      apply lt_of_not_ge
      intro h
      obtain ⟨p,pp,eq⟩ : (0:ℝ)∈k '' P :=
        ord.out (mem_image_of_mem k xp) (mem_image_of_mem k zp) ⟨h,zpos.le⟩
      exact nz p pp eq
    obtain a|a := signed x xp <;> linarith only [a,xp₀,np x xp]
  · refine ⟨-1,?_⟩
    intro x xp
    have xn : k x<0 := lt_of_le_of_ne (le_of_not_gt (fun h=>hs ⟨x,xp,h⟩)) (nz x xp)
    obtain a|a := signed x xp <;> linarith only [a,xn,np x xp]

set_option maxRecDepth 6400 in
set_option maxHeartbeats 6800000 in
theorem the_same_signed_finite_switch_uses_only_the_three_actual_tangents_and_the_same_four_field_receiving_room
    (O P : Set SpaceModel) (oo : IsOpen O) (sub : P ⊆ O) (pc : IsPreconnected P)
    (p : SpaceModel) (hp : p∈O)
    (B : SpaceModel→ChartBilinear) (T n ν : SpaceModel→SpaceTimeModel)
    (dt : SpaceModel→SpaceTimeModel→L[ℝ]ℝ)
    (J : SpaceModel→SpaceModel→L[ℝ]SpaceTimeModel) (Er : SpaceModel→ℂ)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O) (ns : ContDiffOn ℝ ∞ n O)
    (ar : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).re) O)
    (bi : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).im) O) :
    let q := fun y=>1+B y (T y) (T y)
    let d := fun y=>Complex.normSq ((1-Er y)/2)
    let G₀ := fun y=>nativeOriginalEndCylinderRankForm (B y) (T y) (d y)
    let G := fun y=>knActualOriginalSectionTransformedMetricCLM (B y) (T y) (dt y) (d y)
    let ell := fun y=> -(G₀ y (n y) (T y))
    (∀ y∈O, 0<q y ∧ 0<((1-Er y)/2).re ∧ ∀ u v,B y u v=B y v u) →
    (∀ y∈P,dt y (T y)=1 ∧ ∀ v,dt y (J y v)=0) →
    (∀ y∈P,∀ v : SpaceModel,v≠0→0<G₀ y (J y v) (J y v)) →
    (∀ y∈P,G₀ y (n y) (n y)= -1 ∧ ∀ v,G₀ y (n y) (J y v)=0) →
    (∀ y∈P,G y (ν y) (ν y)= -1 ∧ (∀ v,G y (ν y) (J y v)=0) ∧ 0< -(G y (ν y) (T y))) →
    ∃ (W : Set SpaceModel) (N t : SpaceModel→ℝ),IsOpen W ∧ p∈W ∧ W⊆O ∧
      ContDiffOn ℝ ∞ N W ∧ ContDiffOn ℝ ∞ t W ∧
      (∀ y∈W,ell y=0→N y=0 ∧ t y=0) ∧
      (∀ y∈W∩P,N y= -(G y (ν y) (T y))) ∧
      ∀ y∈W∩P,∀ S : ActualPairSlot,
        S.n= -(G y (ν y) (T y)) → S.p= -(knActualReducedErnstValueAt (Er y)).re → t y=S.t := by
  intro q d G₀ G ell good clock gram normal actual
  have qs : ContDiffOn ℝ ∞ q O := contDiffOn_const.add ((bs.clm_apply ts).clm_apply ts)
  have ds : ContDiffOn ℝ ∞ d O := by
    simp only [d,Complex.normSq_apply]
    exact (ar.mul ar).add (bi.mul bi)
  have dp (y : SpaceModel) (hy : y∈O) : 0<d y := by
    rw [show d y=Complex.normSq ((1-Er y)/2) from rfl,Complex.normSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos (good y hy).2.1 (good y hy).2.1) (mul_self_nonneg _)
  have gc (y : SpaceModel) (hy : y∈O) (u v : SpaceTimeModel) : G₀ y u v=G₀ y v u := by
    change nativeOriginalEndCylinderRankForm (B y) (T y) (d y) u v=
      nativeOriginalEndCylinderRankForm (B y) (T y) (d y) v u
    simp only [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
    rw [(good y hy).2.2 u v]
    ring
  have coeff : ContDiffOn ℝ ∞ (fun y=>d y/(q y)^2) O :=
    ds.div (qs.pow 2) (fun y hy=>pow_ne_zero 2 (good y hy).1.ne')
  have ellS : ContDiffOn ℝ ∞ ell O := by
    have sm : ContDiffOn ℝ ∞ (fun y=> -((d y/(q y)^2) * B y (T y) (n y))) O :=
      (coeff.mul ((bs.clm_apply ts).clm_apply ns)).neg
    refine sm.congr (fun y hy=>?_ )
    have pair : G₀ y (T y) (n y)=(d y/(q y)^2)*B y (T y) (n y) := by
      change nativeOriginalEndCylinderRankForm (B y) (T y) (d y) (T y) (n y)=_
      rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
      have qn : 1+B y (T y) (T y)≠0 := (good y hy).1.ne'
      dsimp only [q]
      field_simp [qn] <;> ring
    change -(G₀ y (n y) (T y))=_
    rw [gc y hy (n y) (T y),pair]
  let m := fun y => (ContinuousLinearMap.id ℝ SpaceTimeModel+
    (((q y/d y-1) • dt y).smulRight (T y))) (ν y)
  have hand (y : SpaceModel) (hy : y∈P) :
      G₀ y (m y) (m y)= -1 ∧ (∀ v,G₀ y (m y) (J y v)=0) ∧
        -(G y (ν y) (T y))=(q y/d y)* (-(G₀ y (m y) (T y))) := by
    let A := ContinuousLinearMap.id ℝ SpaceTimeModel+(((q y/d y-1) • dt y).smulRight (T y))
    obtain ⟨pairs,tan,time,_⟩ :=
      the_same_final_section_unit_normal_and_Killing_lapse_are_read_in_its_clock_free_rank_metric_by_the_exact_original_stationary_clock_factor
        (B y) (T y) (dt y) (d y) (dp y (sub hy)).ne'
        (good y (sub hy)).1.ne' (clock y hy).1 (good y (sub hy)).2.2
    have read (u v : SpaceTimeModel) : G y u v=G₀ y (A u) (A v) := pairs u v
    have col (v : SpaceModel) : A (J y v)=J y v := tan _ ((clock y hy).2 v)
    have tt : A (T y)=(q y/d y) • T y := time
    refine ⟨(read (ν y) (ν y)).symm.trans (actual y hy).1,?_,?_⟩
    · intro v
      have row := read (ν y) (J y v)
      rw [col v] at row
      exact row.symm.trans ((actual y hy).2.1 v)
    · change -(G y (ν y) (T y))=(q y/d y)* (-(G₀ y (A (ν y)) (T y)))
      rw [read,tt,map_smul,smul_eq_mul]
      ring
  have mp (y : SpaceModel) (hy : y∈P) : 0< -(G₀ y (m y) (T y)) := by
    by_contra! h
    have b := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (good y (sub hy)).1.le (dp y (sub hy)).le) h
    rw [←(hand y hy).2.2] at b
    exact (not_le_of_gt (actual y hy).2.2) b
  have norms (y : SpaceModel) (hy : y∈P) : m y=n y ∨ m y= -n y :=
    local_same_three_columns_force_the_unit_normal_sign (G₀ y) (J y) (n y) (m y)
      (normal y hy).1 (hand y hy).1 (normal y hy).2 (hand y hy).2.1 (gram y hy)
  let L := fun y=> -(G₀ y (m y) (T y))
  have split (y : SpaceModel) (hy : y∈P) : L y=ell y ∨ L y= -ell y := by
    obtain e|e := norms y hy
    · left
      change -(G₀ y (m y) (T y))= -(G₀ y (n y) (T y))
      rw [e]
    · right
      change -(G₀ y (m y) (T y))= -(-(G₀ y (n y) (T y)))
      rw [e,map_neg,_root_.neg_apply]
  obtain ⟨c,same⟩ := local_one_sign_for_the_actual_nonzero_half O P sub pc ell L ellS mp split
  have sm : ContDiffOn ℝ ∞ (fun y=>c*ell y) O := contDiffOn_const.mul ellS
  let N : SpaceModel→ℝ := fun y=>(q y/d y)*(c*ell y)
  have NS : ContDiffOn ℝ ∞ N O :=
    (qs.div ds (fun y hy=>(dp y hy).ne')).mul sm
  have Nside (y : SpaceModel) (hy : y∈P) : N y= -(G y (ν y) (T y)) := by
    change (q y/d y)*(c*ell y)=_
    rw [same y hy]
    exact (hand y hy).2.2.symm
  obtain ⟨W,t,wo,wp,ws,st,_,_,zt,phys⟩ :=
    the_same_signed_ernst_and_gauss_lapse_supply_the_true_finite_switch_with_its_zero_trace_without_any_replica_potential
      O oo p hp Er N ar bi NS (good p hp).2.1
  refine ⟨W,N,t,wo,wp,ws,NS.mono ws,st,?_,fun y hy=>Nside y hy.2,?_⟩
  · intro y hy ez
    have nz : N y=0 := by
      change (q y/d y)*(c*ell y)=0
      simp only [ez,mul_zero]
    exact ⟨nz,zt y hy nz⟩
  · intro y hy S v w
    exact phys y hy.1 S (v.trans (Nside y hy.2).symm) w

#print axioms the_same_signed_finite_switch_uses_only_the_three_actual_tangents_and_the_same_four_field_receiving_room
end
end EMClassification.Tod3.C30RSeatFlux
