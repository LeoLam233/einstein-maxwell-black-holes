import integration_tod3.RecoveryActualAxialElectricZeroAtSameInnerEnd

/-! In the source orbit, dp=N E and dN=p E fix the signed p branch.
Even one true inner lapse sequence and one positive far measurement suffice.
No preassigned constant, radial potential, positivity of p on the intervening
orbit, or derivative of the inner sequence is required. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem kn_actual_source_orbit_equality_fields_and_one_original_inner_lapse_limit_choose_the_global_d_and_log_potential
    {B:Type*} [TopologicalSpace B] (A:ActualSpatialMetricAtlas B)
    (W:Set B) (Wo:IsOpen W) (Wc:IsPreconnected W)
    (p N:B→ℝ) (E:B→SpaceModel→SpaceModel→L[ℝ]ℝ)
    (posN:∀x∈W,0<N x)
    (pj:∀q y,y∈A.halfWrittenTarget W q→HasFDerivAt (p∘(A.chart q).symm)
      (N ((A.chart q).symm y) • E q y) y)
    (nj:∀q y,y∈A.halfWrittenTarget W q→HasFDerivAt (N∘(A.chart q).symm)
      (p ((A.chart q).symm y) • E q y) y)
    (outer:B) (outW:outer∈W) (outp:0<p outer)
    (inner:ℕ→B) (inW:∀n,inner n∈W) (inN:Tendsto (N∘inner) atTop (𝓝 0)):
    ∃d:ℝ,0≤d ∧ (∀x∈W,p x^2-N x^2=d^2 ∧ 0<p x) ∧
      ∀q y,y∈A.halfWrittenTarget W q→
        HasFDerivAt ((fun x=>Real.log (p x+N x))∘(A.chart q).symm) (E q y) y := by
  let gap:=fun x=>p x^2-N x^2
  have gz (q:B) (y:SpaceModel) (hy:y∈A.halfWrittenTarget W q):
      HasFDerivAt (gap∘(A.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) y:=by
    have P:=pj q y hy
    have L:=nj q y hy
    have P₂:=(P.mul P).sub (L.mul L)
    convert P₂ using 1
    · ext z
      simp [gap,pow_two]
    · ext z
      simp [smul_smul];ring
  have G:=actual_written_zero_derivative_is_one_constant_on_connected_original_side A W Wo Wc gap gz
  let K:=gap outer
  have pc (x:B) (hx:x∈W):p x^2-N x^2=K:=G x hx outer outW
  have lim:Tendsto (fun n=>K+(N (inner n))^2) atTop (𝓝 K):=by
    simpa only [Function.comp_apply,zero_pow (by decide:2≠0),add_zero] using
      (show Tendsto (fun n=>K+(N∘inner) n^2) atTop (𝓝 (K+(0:ℝ)^2)) from tendsto_const_nhds.add (inN.pow 2))
  have nonneg:0≤K:=le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun n=>by linarith only [pc (inner n) (inW n),sq_nonneg (p (inner n))])
  have p0 (x:B) (hx:x∈W):p x≠0:=by
    intro eq
    have h:=pc x hx
    rw [eq,zero_pow (by decide : 2≠0),zero_sub] at h
    linarith only [h,nonneg,sq_pos_of_pos (posN x hx)]
  let sign:=fun x:B=>if 0<p x then (1:ℝ) else -1
  have sz (q:B) (y:SpaceModel) (hy:y∈A.halfWrittenTarget W q):
      HasFDerivAt (sign∘(A.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) y:=by
    let x:=(A.chart q).symm y
    have h:p x<0∨0<p x:=lt_or_gt_of_ne (p0 x hy.2)
    have c:ContinuousAt (p∘(A.chart q).symm) y:=(pj q y hy).continuousAt
    rcases h with neg|pos
    · have e:∀ᶠ z in 𝓝 y,p ((A.chart q).symm z)<0:=c.tendsto.eventually (isOpen_Iio.mem_nhds neg)
      apply (hasFDerivAt_const (𝕜:=ℝ) (-1:ℝ) y).congr_of_eventuallyEq
      exact e.mono (fun z hz=>by
        change (if 0<p ((A.chart q).symm z) then (1:ℝ) else -1)= -1
        simp [not_lt.mpr hz.le])
    · have e:∀ᶠ z in 𝓝 y,0<p ((A.chart q).symm z):=c.tendsto.eventually (isOpen_Ioi.mem_nhds pos)
      apply (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).congr_of_eventuallyEq
      exact e.mono (fun z hz=>by
        change (if 0<p ((A.chart q).symm z) then (1:ℝ) else -1)=1
        simp [hz])
  have sg:=actual_written_zero_derivative_is_one_constant_on_connected_original_side A W Wo Wc sign sz
  have pp (x:B) (hx:x∈W):0<p x:=by
    by_contra h
    have eq:=sg x hx outer outW
    norm_num [sign,h,outp] at eq
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,fun x hx=>⟨(pc x hx).trans (Real.sq_sqrt nonneg).symm,pp x hx⟩,?_⟩
  intro q y hy
  have nz:(p∘(A.chart q).symm) y+(N∘(A.chart q).symm) y≠0:=
    (add_pos (pp _ hy.2) (posN _ hy.2)).ne'
  have logD:=((pj q y hy).add (nj q y hy)).log nz
  let z:=(A.chart q).symm y
  change HasFDerivAt ((fun x=>Real.log (p x+N x))∘(A.chart q).symm)
    ((p z+N z)⁻¹ • (N z • E q y+p z • E q y)) y at logD
  rw [←add_smul,add_comm (N z) (p z),smul_smul,inv_mul_cancel₀ (show p z+N z≠0 from nz),one_smul] at logD
  exact logD

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_source_orbit_equality_fields_and_one_original_inner_lapse_limit_choose_the_global_d_and_log_potential
