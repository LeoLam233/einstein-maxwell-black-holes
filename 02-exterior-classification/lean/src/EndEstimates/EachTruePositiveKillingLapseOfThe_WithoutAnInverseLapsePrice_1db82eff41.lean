import C30RTod5TheBoundedActualExtremeMetricAndInverseWithTheirOwnPressureMarginLiveInOneCompactOriginalConormalPriceBook
import C30RTod6TheActualHorizontalGramAndThePositivePhysicalLapseAreSmoothFunctionsOfTheirOwnTrueWrittenEndPrimitives
import C30RTod6EverySmoothPhysicalEndObservableKeepsTheSameRoofRateInEachOfItsSpatialJetsWithOrderDependentScaleThresholds

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "S₆" => Tod5PhysicalMatrixAndGraphSlope
local notation "J₆" => (S₆ × (E × ℝ))

private def trueChargedLapseNumerator6 (a:J₆):ℝ:=
  a.2.2*(a.2.1 0-∑i:Ix3,a.1.2 i*a.2.1 i.succ)

private theorem trueChargedLapseNumeratorSmooth6 : ContDiff ℝ ∞ trueChargedLapseNumerator6:=by
  let tc(i:Ix4):ContDiff ℝ ∞ (fun a:J₆=>a.2.1 i):=
    (axisRead i).contDiff.comp (contDiff_fst.comp contDiff_snd)
  let pc(i:Ix3):ContDiff ℝ ∞ (fun a:J₆=>a.1.2 i):=
    (show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).contDiff.comp (contDiff_snd.comp contDiff_fst)
  exact (contDiff_snd.comp contDiff_snd).mul ((tc 0).sub (ContDiff.sum (fun i _=>(pc i).mul (tc i.succ))))

private theorem truePhysicalConormalPressureSmooth6:
    ContDiffOn ℝ ∞ c30rTod5OwnMatrixConormalPressure c30rTod5PhysicalSlopeCurrentRoom:=by
  let D:=c30rTod5PhysicalSlopeCurrentRoom
  let proj(i j:Ix4):M4→L[ℝ]ℝ:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i)
  have g(i j:Ix4):ContDiff ℝ ∞ (fun a:S₆=>a.1 i j):=(proj i j).contDiff.comp contDiff_fst
  have q(i j:Ix4):ContDiffOn ℝ ∞ (fun a:S₆=>a.1⁻¹ i j) D:=
    actualMatrix_inverse_coefficient_contDiffOn _ Prod.fst (fun i j=>(g i j).contDiffOn) (fun a ha=>ha.1.ne) i j
  have p(i:Ix3):ContDiff ℝ ∞ (fun a:S₆=>a.2 i):=
    (show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).contDiff.comp contDiff_snd
  exact ((contDiffOn_const.sub (q 0 0)).add (contDiffOn_const.mul
    (ContDiffOn.sum (fun i _=>(q 0 i.succ).mul (p i).contDiffOn)))).sub
      (ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>((q i.succ j.succ).mul (p i).contDiffOn).mul (p j).contDiffOn)))

/-- Read either original unit normal on its own true graph. The metric,
slope, stationary column and original Ernst factor, not the lapse or an
inverse lapse, are the controlled primitives. Each interior jet may use
its own positive-scale cutoff and its own sign germ. -/
theorem c30rTod6_the_true_physical_conormal_of_a_charged_graph_delivers_every_strict_subcritical_spatial_lapse_jet_without_division_by_a_vanishing_normal_read
    {ι:Type*}(l:Filter ι)(ε:ι→ℝ)(book:ι→V→J₆)(N:ι→V→ℝ)
    (z:V)(r R γ s:ℝ)(rp:0<r)(rR:r<R)(sg:s<γ)
    (D d m:ℝ)(D₀:0≤D)(dp:0<d)(mp:0<m)
    (regular:∀t,ContDiffOn ℝ ∞ (book t) (ball z R))
    (room:∀t x,x∈ball z R→let a:=book t x
       ‖a.1.1‖≤D ∧ ‖a.1.1⁻¹‖≤D ∧ ‖a.1.2‖≤D ∧ a.1.1.det≤ -d ∧
       m≤c30rTod5OwnMatrixConormalPressure a.1 ∧ ‖a.2.1‖≤D ∧ |a.2.2|≤D)
    (measure:∀t x,x∈ball z R→let a:=book t x;0<N t x ∧
       c30rTod5OwnMatrixConormalPressure a.1*(N t x)^2=
         (a.2.2*(a.2.1 0-∑i:Ix3,a.1.2 i*a.2.1 i.succ))^2)
    (small:∀ᶠ t in l,ε t∈Ioc (0:ℝ) 1)
    (first:∃A≥0,∀ᶠt in l,∀x∈ball z R,let a:=book t x
        |a.2.1 0|≤A*(ε t)^γ ∧ ∀i:Ix3,|a.1.2 i|≤A*(ε t)^γ)
    (jets:∀K:Set V,IsCompact K→K⊆ball z R→∀j:ℕ,∃B≥0,∀ᶠt in l,∀x∈K,
        ‖iteratedFDeriv ℝ j (book t) x‖≤B)
    (n:ℕ):∃A≥0,∀ᶠt in l,∀x∈closedBall z r,‖iteratedFDeriv ℝ n (N t) x‖≤A*(ε t)^s:=by
  classical
  let Ω:Set J₆:=Prod.fst ⁻¹' c30rTod5PhysicalSlopeCurrentRoom
  let P:J₆→ℝ:=fun a=>c30rTod5OwnMatrixConormalPressure a.1
  let F:J₆→ℝ:=fun a=>trueChargedLapseNumerator6 a/Real.sqrt (P a)
  have roomO:IsOpen Ω:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room.1.preimage continuous_fst
  have ps:ContDiffOn ℝ ∞ P Ω:=truePhysicalConormalPressureSmooth6.comp contDiff_fst.contDiffOn (fun _ h=>h)
  have fs:ContDiffOn ℝ ∞ F Ω:=trueChargedLapseNumeratorSmooth6.contDiffOn.div
    (ps.sqrt (fun _ h=>h.2.ne')) (fun _ h=>(Real.sqrt_pos.mpr h.2).ne')
  obtain ⟨K,Kc,Kin,_,_,_,enter⟩:=
    c30rTod5_one_actual_determinant_inverse_and_conormal_price_puts_every_true_written_metric_and_slope_in_one_compact_regular_chamber D d m dp mp
  let C:=K×ˢ(closedBall (0:E) D×ˢ Icc (-D) D)
  have Cc:IsCompact C:=Kc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have CO:C⊆Ω:=fun _ h=>Kin h.1
  have inC(t:ι):MapsTo (book t) (ball z R) C:=by
    intro x hx
    obtain ⟨mat,inv,slope,det,pre,col,fac⟩:=room t x hx
    exact ⟨enter _ _ mat inv slope det pre,by simpa only [mem_closedBall,dist_zero_right] using col,abs_le.mp fac⟩
  obtain ⟨a,ap,af⟩:=first
  have rate:∃B≥0,∀ᶠt in l,∀x∈ball z R,|F (book t x)|≤B*(ε t)^γ:=by
    refine ⟨D*(a+3*a*D)/Real.sqrt m,by positivity,?_⟩
    filter_upwards [af,small] with t ht he x hx
    let v:=book t x
    obtain ⟨_,_,_,_,mz,tz,fz⟩:=room t x hx
    obtain ⟨time,slope⟩:=ht x hx
    have sq:0<Real.sqrt m:=Real.sqrt_pos.mpr mp
    have den:Real.sqrt m≤Real.sqrt (P v):=Real.sqrt_le_sqrt mz
    have term(i:Ix3):|v.2.1 i.succ|≤D:=by
      have h:‖v.2.1 i.succ‖^2≤∑j:Ix4,‖v.2.1 j‖^2:=
        Finset.single_le_sum (fun j _=>sq_nonneg ‖v.2.1 j‖) (Finset.mem_univ i.succ)
      have c:‖v.2.1 i.succ‖≤‖v.2.1‖:=by
        rw [PiLp.norm_eq_of_L2]
        exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt h)
      simpa only [Real.norm_eq_abs] using c.trans tz
    have vv:0≤(ε t)^γ:=Real.rpow_nonneg he.1.le _
    have cols:|∑i:Ix3,v.1.2 i*v.2.1 i.succ|≤3*(a*(ε t)^γ)*D:=by
      calc _≤∑i:Ix3,|v.1.2 i*v.2.1 i.succ|:=Finset.abs_sum_le_sum_abs _ _
           _≤∑_:Ix3,(a*(ε t)^γ)*D:=Finset.sum_le_sum (fun i _=>by rw [abs_mul];exact mul_le_mul (slope i) (term i) (abs_nonneg _) (mul_nonneg ap vv))
           _=_:=by norm_num [Ix3,Finset.sum_const,nsmul_eq_mul] <;> ring
    have num:|trueChargedLapseNumerator6 v|≤D*((a+3*a*D)*(ε t)^γ):=by
      unfold trueChargedLapseNumerator6
      rw [abs_mul]
      refine mul_le_mul fz ?_ (abs_nonneg _) D₀
      exact ((abs_sub _ _).trans (add_le_add time cols)).trans_eq (by ring)
    change |trueChargedLapseNumerator6 v/Real.sqrt (P v)|≤_
    rw [abs_div,abs_of_pos (sq.trans_le den)]
    calc _≤(D*((a+3*a*D)*(ε t)^γ))/Real.sqrt (P v):=div_le_div_of_nonneg_right num (Real.sqrt_nonneg _)
         _≤(D*((a+3*a*D)*(ε t)^γ))/Real.sqrt m:=div_le_div_of_nonneg_left (by positivity) sq den
         _=_:=by ring
  obtain ⟨C₀,Cp,paid⟩:=c30rTod6_the_smooth_real_read_of_a_single_compact_physical_primitive_book_keeps_each_strict_subcritical_rate_in_every_spatial_derivative
    l ε F book Ω C roomO Cc CO fs z r R γ s rp rR sg regular inC small rate jets n
  refine ⟨C₀,Cp,?_⟩
  filter_upwards [paid] with t ht x hx
  have xb:=closedBall_subset_ball rR hx
  have ac:ContinuousAt (trueChargedLapseNumerator6∘book t) x:=
    (trueChargedLapseNumeratorSmooth6.continuous.continuousAt).comp ((regular t).continuousOn.continuousAt (isOpen_ball.mem_nhds xb))
  have mpₓ:∀ᶠy in 𝓝 x,0<P (book t y):=(isOpen_ball.eventually_mem xb).mono (fun y hy=>mp.trans_le (room t y hy).2.2.2.2.1)
  have npₓ:∀ᶠy in 𝓝 x,0<N t y:=(isOpen_ball.eventually_mem xb).mono (fun y hy=>(measure t y hy).1)
  have idₓ:∀ᶠy in 𝓝 x,P (book t y)*(N t y)^2=(trueChargedLapseNumerator6 (book t y))^2:=
    (isOpen_ball.eventually_mem xb).mono (fun y hy=>(measure t y hy).2)
  rcases (Tod3.C30RSeatFlux.c30rTod6_the_actual_positive_lapse_has_a_smooth_signed_scalar_read_on_its_physical_germ_without_a_lower_bound_on_that_lapse
    (P∘book t) (N t) (trueChargedLapseNumerator6∘book t) x ac mpₓ npₓ idₓ).2 with plus|minus
  · change N t=ᶠ[𝓝 x] F∘book t at plus
    rw [(plus.iteratedFDeriv ℝ n).eq_of_nhds];exact ht x hx
  · change N t=ᶠ[𝓝 x] -(F∘book t) at minus
    rw [(minus.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_neg_apply,norm_neg]
    exact ht x hx
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_true_physical_conormal_of_a_charged_graph_delivers_every_strict_subcritical_spatial_lapse_jet_without_division_by_a_vanishing_normal_read
