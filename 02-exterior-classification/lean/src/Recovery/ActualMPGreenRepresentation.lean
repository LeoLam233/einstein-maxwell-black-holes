import integration_tod3.RecoveryActualMPGreenInnerLimit
import integration_tod3.RecoveryActualMPInnerGradient

/-! C30R static reconstruction. One true positive harmonic
potential on the developed finite-puncture space, diverging at
each actual inner end and decaying at the same outer end, is the
sum of its own strictly positive incoming radial fluxes. This
uses the original finite Green identities with true shrinking
spheres and the ordinary remote sphere; there are no boundary
readout or representation premises. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 850000 in
theorem actual_MP_positive_harmonic_finite_pole_representation
    {I : Type*} [Fintype I] (p : I→SpaceModel) (inj : Injective p)
    (V : SpaceModel→ℝ) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0)
    (positive : ∀ x∉range p,0<V x)
    (endV : ∀ i,Tendsto V (𝓝[≠] p i) atTop)
    (decay : ∀ ε : ℝ,0<ε → ∃ T : ℝ,∀ y : SpaceModel,T≤‖y‖ → |V y|≤ε) :
    ∃ m : I→ℝ,(∀ i,0<m i) ∧
      (∀ a∉range p,V a=∑ i : I,m i*‖a-p i‖⁻¹) ∧
      ∃ d : ℝ,0<d ∧ ∀ i (r : ℝ),0 < r → r < d →
        actualMPOuterRadialFlux V (p i) r = -4*Real.pi*m i := by
  classical
  obtain ⟨d,m,A,C,d0,coeff,flux,grad⟩ :=
    actual_MP_true_inner_pole_flux_and_gradient p inj V V2 ΔV positive endV
  refine ⟨m,fun i=>(coeff i).1,?_ ,⟨d,d0,fun i r r0 rd=>(flux i r r0 rd).1⟩⟩
  intro a aO
  let O : Set SpaceModel := (range p)ᶜ
  have Oo : IsOpen O := (finite_range p).isClosed.isOpen_compl
  have Va : ContDiffAt ℝ 2 V a := (V2 a aO).contDiffAt (Oo.mem_nhds aO)
  let q : Option I→SpaceModel := fun i=>i.elim a p
  have qi : Injective q := by
    intro i j e
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (aO ⟨j,e.symm⟩)
    | some i =>
      cases j with
      | none => exact False.elim (aO ⟨i,e⟩)
      | some j => exact congrArg some (inj e)
  obtain ⟨e,e0,separate⟩ := actual_MP_finite_center_separation q qi
  let δ := min d e
  have δ0 : 0<δ := lt_min d0 e0
  have δd : δ≤d := min_le_left _ _
  have δe : δ≤e := min_le_right _ _
  have apart (i j : Option I) (ne : i≠j) : 8*δ≤dist (q i) (q j) :=
    (mul_le_mul_of_nonneg_left δe (by norm_num)).trans (separate i j ne)
  have ap (i : I) : 8*δ≤dist (p i) a := apart (some i) none (by simp)
  let u : ℕ→ℝ := fun n=>δ/((n:ℝ)+2)
  have nP (n : ℕ) : 0<(n:ℝ)+2 := by positivity
  have u0 (n : ℕ) : 0<u n := div_pos δ0 (nP n)
  have ud (n : ℕ) : u n<δ := by
    dsimp [u]
    rw [div_lt_iff₀ (nP n)]
    nlinarith only [δ0,Nat.cast_nonneg (α:=ℝ) n, mul_nonneg δ0.le (Nat.cast_nonneg (α:=ℝ) n)]
  have uD (n : ℕ) : u n<d := (ud n).trans_le δd
  have nL : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro t
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop t] with n hn
    linarith only [hn]
  have ul : Tendsto u atTop (𝓝 0) := by
    rw [show u=(fun n : ℕ=>δ*(((n:ℝ)+2)⁻¹)) from funext (fun n=>div_eq_mul_inv _ _)]
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp nL).const_mul δ
  have uL : Tendsto u atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ul,Eventually.of_forall u0⟩
  obtain ⟨E,hE⟩ := (finite_range (fun i=>q i-a)).isCompact.isBounded.exists_norm_le
  let R : ℕ→ℝ := fun n=>max E 0+2*δ+1+n
  have R0 (n : ℕ) : 0<R n := by unfold R; linarith only [δ0,le_max_right E 0,Nat.cast_nonneg (α:=ℝ) n]
  have Rlim : Tendsto R atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (x-(max E 0+2*δ+1))] with n hn
    unfold R
    linarith only [hn]
  have wide (n : ℕ) (i : Option I) : dist (q i) a+2*δ < R n := by
    rw [dist_eq_norm]
    have nE := (hE (q i-a) ⟨i,rfl⟩).trans (le_max_left E 0)
    unfold R
    linarith only [nE,Nat.cast_nonneg (α:=ℝ) n]
  have psubset : range p⊆range q := by rintro x ⟨i,rfl⟩; exact ⟨some i,rfl⟩
  have outs (n : ℕ) (ang : GraphUnitSphere) : actualMPGreenSpherePoint a (R n) ang∈O := by
    change actualMPGreenSpherePoint a (R n) ang∉range p
    rintro ⟨i,eq⟩
    have H := actual_MP_sphere_ray_dist a (R n) ang
    rw [←eq,abs_of_pos (R0 n)] at H
    have T := wide n (some i)
    change dist (p i) a+2*δ < R n at T
    linarith only [H,T,δ0]
  have inn (i : I) (n : ℕ) (ang : GraphUnitSphere) : actualMPGreenSpherePoint (p i) (u n) ang∈O := by
    change actualMPGreenSpherePoint (p i) (u n) ang∉range p
    rintro ⟨j,eq⟩
    have H := actual_MP_sphere_ray_dist (p i) (u n) ang
    rw [←eq,abs_of_pos (u0 n)] at H
    by_cases h : j=i
    · subst j
      rw [dist_self] at H
      exact (u0 n).ne' H.symm
    · have t := apart (some j) (some i) (fun h' => h (Option.some.inj h'))
      change 8*δ≤dist (p j) (p i) at t
      linarith only [H,t,ud n,δ0]
  have V1 : ContDiffOn ℝ 1 V O := V2.of_le (by norm_num)
  let G := actualMPGreenKernel a
  let J := actualMPWrittenGreenCurrent G V
  let outer := fun n=>actual_MP_spherical_flux J a (R n)
  let trial := fun n=>actual_MP_spherical_flux J a (u n)
  let inner := fun i n=>actual_MP_spherical_flux J (p i) (u n)
  let c := ∑ i : I,-4*Real.pi*m i
  have Couter (n : ℕ) : actualMPOuterRadialFlux V a (R n)=c := by
    have w (i : I) : dist (p i) a+2*δ < R n := wide n (some i)
    have s (i j : I) (ne : i≠j) : 8*δ≤dist (p i) (p j) := apart (some i) (some j) (fun h' => ne (Option.some.inj h'))
    have F := actual_MP_outer_nominal_flux_constant_from_inner_faces p a (R n) δ (R0 n) w s
      (fun _=>δ/2) (fun _=>by positivity) (fun _=>by linarith only [δ0]) V V2 ΔV
    rw [F]
    exact Finset.sum_congr rfl (fun i _=>(flux i (δ/2) (by positivity)
      (by linarith only [δd,δ0])).1)
  have Vout (n : ℕ) := actual_MP_sphere_traces_of_local_field V O Oo V1 a (R n) (outs n)
  have outerL : Tendsto outer atTop (𝓝 0) :=
    actual_MP_outer_true_Green_face_vanishes_at_any_total_flux V a R c R0 Rlim decay
      (fun n=>actual_MP_any_continuous_true_sphere_trace_integrable _ (Vout n).1)
      (fun n=>actual_MP_any_continuous_true_sphere_trace_integrable _ (Vout n).2) Couter
  have trialL : Tendsto trial atTop (𝓝 (4*Real.pi*V a)) :=
    (actual_MP_center_green_trace_tends_to_value V a Va).comp uL
  have innerL (i : I) : Tendsto (inner i) atTop (𝓝 (G (p i)*(-4*Real.pi*m i))) := by
    apply actual_MP_inner_green_face_limit_same_potential V O Oo V1
      (fun x hx=>(positive x hx).le) a (p i) δ δ0 (by linarith only [ap i,δ0])
      u u0 (fun n=>(ud n).le) ul (inn i) (-4*Real.pi*m i) (A i) (4*Real.pi*m i) (C i)
      (fun n=>(flux i (u n) (u0 n) (uD n)).1) (fun n=>(flux i (u n) (u0 n) (uD n)).2)
    intro n ang
    let x := actualMPGreenSpherePoint (p i) (u n) ang
    have e : ‖x-p i‖=u n := by rw [←dist_eq_norm,actual_MP_sphere_ray_dist,abs_of_pos (u0 n)]
    simpa only [e] using grad i x (e.symm ▸ u0 n) (e.symm ▸ uD n)
  have eQ (x : SpaceModel) (hx : x∉range q) : x≠a := fun h=>hx ⟨none,h.symm⟩
  have G2 : ContDiffOn ℝ 2 G ((range q)ᶜ) :=
    fun x hx=>((actual_MP_kernel_local_contDiff a x (eQ x hx)).of_le (by simp)).contDiffWithinAt
  have F (n : ℕ) : outer n=trial n+∑ i : I,inner i n := by
    have Q := actual_MP_exact_faces_for_small_original_radii q a (R n) δ (R0 n) (wide n) apart
      (fun _=>u n) (fun _=>u0 n) (fun _=>(ud n).le) G V G2 (V2.mono (compl_subset_compl.mpr psubset))
      (fun x hx=>actual_MP_kernel_is_native_harmonic_off_center a x (eQ x hx))
      (fun x hx=>ΔV x (fun e=>hx (psubset e)))
    rw [Fintype.sum_option] at Q
    exact Q
  have P := trialL.add (tendsto_finsetSum Finset.univ (fun i _=>innerL i))
  have Z := tendsto_nhds_unique (P.congr (fun n=>(F n).symm)) outerL
  have Q : (∑ i : I,G (p i)*(-4*Real.pi*m i))=-(4*Real.pi)*(∑ i : I,m i*‖a-p i‖⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold G actualMPGreenKernel
    rw [norm_sub_rev (p i) a]
    ring
  rw [Q] at Z
  have q0 : 0<4*Real.pi := by positivity [Real.pi_pos]
  apply mul_left_cancel₀ q0.ne'
  linarith only [Z]

#print axioms actual_MP_positive_harmonic_finite_pole_representation
end
end EMClassification.Tod3.Recovery

