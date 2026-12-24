import integration_tod3.RestActualNativeADMBookZeroInnerMass
import integration_tod3.RestActualNativeADMBookAmbientWindows
import integration_tod3.RestActualNativeADMBookOuterAdaptedFields

/-! Exclusion of an empty family of physical internal ends, read from
the same original stationary maximal graph which gives the ADM mass.
Construct the proper time/radius pair and all local ambient windows,
including the matching outer tube, on the original spacetime. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem RestMassActualOneGraphNativeADMBook.original_horizon_excludes_no_inner_ends
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (noInner : ∀ r>K.late.R,IsCompact
      {x|¬(x∈(K.atlas.chart K.p).source ∧ r<‖(K.atlas.chart K.p) x‖)}) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u → False := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro us
  let Y := OrbitSpace H.flow H.outside
  let T := restMassActualOriginalGraphGlobalProduct D.product u
  let E := K.atlas.chart K.p
  let a₀ := K.late.R+1
  let ρ := restMassActualCofinalRadius E a₀
  let clock := restMassActualNativeGraphNormalizedClock D u
  let radial := restMassNativeProductRadius T ρ
  have La : K.late.R<a₀ := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨rC,rK⟩ := rest_mass_actual_cofinal_radius_produced_from_compact_cores E K.late.R a₀ La
    (K.closedTail a₀ La) noInner
  obtain ⟨Ct,Ci⟩ := rest_mass_actual_original_graph_global_product_smooth_both_ways
    D.product u us D.productSmooth D.productInverseSmooth
  let B : (ℝ×Y)≃ₜ H.actualOutsideOpen :=
    { toEquiv := T,continuous_toFun := Ct.continuous,continuous_invFun := Ci.continuous }
  have properBook := rest_mass_actual_same_product_clock_radius_one_sided_proper B ρ rC rK
  have radC : ContinuousOn radial H.outside := properBook.1
  have proper (a c d : ℝ) : IsCompact (H.outside∩{y | |clock y-a|≤c ∧ radial y≤d}) := by
    have z := properBook.2.2 (a / D.a) (c / D.a) d
    have X : H.outside∩{y | |clock y-a|≤c ∧ radial y≤d}=
        H.outside∩{y | |restMassNativeProductClock T y-a/D.a|≤c/D.a ∧ radial y≤d} := by
      ext y
      have same (t : ℝ) : D.a*t-a=D.a*(t-a/D.a) := by
        field_simp [D.a0.ne']
      change (y∈H.outside ∧ |D.a*restMassNativeProductClock T y-a|≤c ∧ radial y≤d) ↔
        (y∈H.outside ∧ |restMassNativeProductClock T y-a/D.a|≤c/D.a ∧ radial y≤d)
      rw [same,abs_mul,abs_of_pos D.a0,mul_comm D.a,←le_div_iff₀ D.a0]
    rw [X]
    exact z
  obtain ⟨_,N1,Q0⟩ := K.zero_mass_without_inner_ends cut noInner
  have d : Module.finrank ℝ SpaceTimeModel=4 := finrank_euclideanSpace_fin
  let L := restMassActualWholeTubeCriticalData H τ D D.cutRadius le_rfl
  obtain ⟨R,RW,mix⟩ := rest_mass_actual_original_graph_far_speed_coefficients L K.late
  let r := max R (max D.productRadius D.cutRadius)
  let r' := max a₀ r
  apply rest_mass_actual_original_horizon_forbids_no_inner_parallel_graph H clock radial r' (1/2) (12*K.late.wBound)
    (by norm_num) proper radC
  · intro a z hz
    let A := extChartAt STModel a
    let q := (T.symm ⟨A.symm z,hz.2⟩).2
    obtain ⟨G,_,domain,_⟩ := K.true_ambient_window tag a q us
    have zh : z∈G.U := (domain z hz).mpr (K.atlas.memSource q)
    exact ⟨G.afterZeroMass d N1 Q0,zh⟩
  · intro a z hz hr
    let A := extChartAt STModel a
    let q := (T.symm ⟨A.symm z,hz.2⟩).2
    have rr (y : SpaceTimeModel) (hy : y∈A.target∩A.symm ⁻¹' H.outside) :
        radial (A.symm y)=ρ (T.symm ⟨A.symm y,hy.2⟩).2 := by
      have hO : A.symm y∈(H.actualOutsideOpen : Set M) := hy.2
      unfold radial restMassNativeProductRadius
      rw [dite_eq_left hO]
    have J : r'<ρ q := (rr z hz) ▸ hr
    obtain ⟨qS,_,_⟩ := rest_mass_actual_cofinal_radius_has_real_far_germ E a₀ r'
      (le_max_left a₀ r) q J
    obtain ⟨G,GB,domain,writer⟩ := K.true_ambient_window tag a K.p us
    have zh : z∈G.U := (domain z hz).mpr qS
    let Q := G.U∩(radial ∘ A.symm) ⁻¹' Ioi r'
    have Qo : IsOpen Q := (radC.comp ((continuousOn_extChartAt_symm a).mono
      (GB.trans inter_subset_left)) (fun y hy=>(GB hy).2)).isOpen_inter_preimage G.Uo isOpen_Ioi
    let P : RestMassActualStationaryGraphWindow (K.foliation K.p) (coordTensor H.g a)
        (clock ∘ A.symm) := {
      U := Q
      f := G.f
      Uo := Qo
      physical := G.physical.mono inter_subset_left
      maps := fun _ hy=>G.maps hy.1
      smooth := fun y hy=>G.smooth y hy.1
      rank := fun y hy=>G.rank y hy.1
      clock := G.clock.mono inter_subset_left
      written := G.written
      stationary := G.stationary
      lapse := G.lapse
      normal := G.normal }
    have qr : z∈Q := ⟨zh,hr⟩
    have rad (y : SpaceTimeModel) (hy : y∈Q) :
        radial (A.symm y)=‖restActualGraphProjection (G.f y)‖ := by
      have jb := GB hy.1
      let w := (T.symm ⟨A.symm y,jb.2⟩).2
      have H₁ : r'<ρ w := (rr y jb) ▸ hy.2
      have eq := (rest_mass_actual_cofinal_radius_has_real_far_germ E a₀ r'
        (le_max_left a₀ r) w H₁).2.2.eq_of_nhds
      rw [writer y jb hy.1]
      unfold restMassActualProductChartWrite
      rw [rest_actual_graph_projection_slice]
      exact (rr y jb).trans eq
    let x := restActualGraphProjection (G.f z)
    have Rx : r<‖x‖ := (le_max_right a₀ r).trans_lt (rad z qr ▸ hr)
    have Rr : R≤r := le_max_left _ _
    have x0 : x≠0 := by
      intro xz
      rw [xz,norm_zero] at Rx
      linarith only [Rx,Rr,RW,K.late.R1]
    have far := K.same_outer_adapted_harmonic_fields tag cut r (RW.trans Rr)
      ((le_max_left D.productRadius D.cutRadius).trans (le_max_right _ _))
      ((le_max_right D.productRadius D.cutRadius).trans (le_max_right _ _)) us (G.f z) Rx
    let A₀ := P.afterZeroMass d N1 Q0
    have j := mix x (Rr.trans_lt Rx) (K.foliation K.p).W (G.f z) (G.maps zh) rfl
      far.1 far.2.1 far.2.2.1 far.2.2.2 (A₀.lapseOne _ (G.maps zh))
    exact ⟨A₀,qr,x0,fun y hy=>rad y hy,j.1,j.2⟩

#print axioms RestMassActualOneGraphNativeADMBook.original_horizon_excludes_no_inner_ends
end
end EMClassification.Tod3.RestHarmonic
