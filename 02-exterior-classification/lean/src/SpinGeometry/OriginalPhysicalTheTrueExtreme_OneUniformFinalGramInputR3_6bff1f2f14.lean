import C30RSeatSpin.OriginalPhysicalTheTrueScaledKillingFieldAndWrittenMetricGiveItsOwnUniformOriginalStationaryNormRemainderR3
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! The original all-time corotating metric error, exact stationary
small-time leg, and three ADM potential errors give the single triple
used in the actual final Gram. This also retains the pointwise
projective margins on precisely the same physical annulus. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic StationaryRicci ChartCovariance Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

private theorem small_native_physical_scale_eventually_in_positive_interval
    {I : Type*} (l : Filter I) (a : I→ℝ)
    (a₀ : Tendsto a l (𝓝 0)) (ap : ∀ᶠ n in l,0<a n) {b : ℝ} (bp : 0<b) :
    ∀ᶠ n in l,a n∈Ioo (0:ℝ) b := by
  filter_upwards [ap,a₀.eventually (Iio_mem_nhds bp)] with n h h'
  exact ⟨h,h'⟩

private theorem small_native_physical_scale_linear_norm_error
    {I P B : Type*} [NormedAddCommGroup B] (l : Filter I) (W : Set P)
    (a : I→ℝ) (a₀ : Tendsto a l (𝓝 0)) (ap : ∀ᶠ n in l,0<a n)
    (f : I→P→B) (g : P→B) (d L : ℝ) (dp : 0<d) (L₀ : 0≤L)
    (cost : ∀n,a n∈Ioo (0:ℝ) d→∀x∈W,‖f n x-g x‖≤L*a n) :
    TendstoUniformlyOn f g l W := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro b bp
  have w := small_native_physical_scale_eventually_in_positive_interval l a a₀ ap
    (lt_min dp (div_pos bp (by positivity : 0<L+1)))
  filter_upwards [w] with n hn
  intro x hx
  rw [dist_comm,dist_eq_norm]
  have z := cost n ⟨hn.1,hn.2.trans_le (min_le_left _ _)⟩ x hx
  have h := (lt_div_iff₀ (show 0<L+1 by positivity)).mp (hn.2.trans_le (min_le_right _ _))
  nlinarith only [z,h,hn.1]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 900000 in
theorem the_same_all_real_time_original_metric_generator_and_ADM_potential_rows_give_the_joint_uniform_Ernst_ambient_limit_and_late_projective_margins
    {I : Type*} (l : Filter I) (ε : I→ℝ) (ec : Tendsto ε l (𝓝 0)) (ep : ∀ᶠ n in l,0<ε n)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (W : Set E)
    (write : ℝ→E→M) (G₀ : Cov2) (Tε : ℝ→E→E) (Y : E→E)
    (eH bH cH : E→ℝ) (κ B C δ : ℝ) (Bn : 0≤B) (Cn : 0≤C) (δp : 0<δ) :
    let α := D.a⁻¹
    let f₀ := fun z=> -(α^2*chartB G₀ z (Y z) (Y z))
    let U₀ := fun z=>Complex.mk ((1-f₀ z+(α*eH z)^2+(α*bH z)^2)/2) (-(α^2*cH z)/2)
    let U := fun a z=>(1-knActualRawPhysicalMarkedErnst H D (write a z))/2
    let T := fun a z=>α • Tε a z
    let P₀ := fun z=>(G₀ z,α • Y z,U₀ z)
    let P := fun n z=>(restMassActualNativeSpacetimeTensorPull (write (ε n)) H.g z,T (ε n) z,U (ε n) z)
    (∀z∈W,‖Y z‖≤B ∧ (∀i j : Ix4,|G₀ z i j|≤B) ∧ 0≤chartB G₀ z (Y z) (Y z) ∧
      |eH z|≤B ∧ |bH z|≤B ∧ |cH z|≤B) →
    (∀a∈Ioo (0:ℝ) δ,∀z∈W,
      (mfderiv NativeSpaceTimeModel STModel (write a) z) (Tε a z)=H.T (write a z) ∧
      Tε a z-Y z=(a*κ) • eAxis 0 ∧
      (∀i j : Ix4,|restMassActualNativeSpacetimeTensorPull (write a) H.g z i j-G₀ z i j|≤C*a) ∧
      |D.electric (write a z)-eH z|≤C*a ∧ |D.magnetic (write a z)-bH z|≤C*a ∧
      |D.twist (write a z)-cH z|≤C*a) →
    TendstoUniformlyOn P P₀ l W ∧ (∀z∈W,(1:ℝ)/2≤(U₀ z).re) ∧
    ∃A≥0,∀ᶠ n in l,∀z∈W,
      ‖T (ε n) z‖≤A ∧ ‖U (ε n) z‖≤A ∧
      ‖knActualOriginalCoulombPotentialAt H D (write (ε n) z)‖≤A ∧
      (1:ℝ)/4≤(U (ε n) z).re ∧
      (1:ℝ)/2≤1+H.g (write (ε n) z) (α • H.T (write (ε n) z)) (α • H.T (write (ε n) z)) ∧
      (mfderiv NativeSpaceTimeModel STModel (write (ε n)) z) (T (ε n) z)=α • H.T (write (ε n) z) := by
  intro α f₀ U₀ U T P₀ P base pay
  obtain ⟨A,L,d,An,Ln,dp,dδ,f₀b,err⟩ :=
    the_same_true_scaled_event_metric_and_its_exact_small_time_leg_pay_the_uniform_ADM_stationary_square_to_the_actual_angular_model
      D W write G₀ Tε Y κ B C δ Bn Cn δp
      (fun z hz=>⟨(base z hz).1,(base z hz).2.1,(base z hz).2.2.1⟩)
      (fun a ha z hz=>⟨(pay a ha z hz).1,(pay a ha z hz).2.1,(pay a ha z hz).2.2.1⟩)
  let m := max A B
  let N := max L C
  have m₀ : 0≤m := An.trans (le_max_left _ _)
  have N₀ : 0≤N := Ln.trans (le_max_left _ _)
  obtain ⟨m',K,Uerr,d',mm,K₀,Un,dp',dd',ex⟩ :=
    the_actual_same_scaled_Einstein_Maxwell_stationary_norm_and_its_three_original_ADM_potentials_approach_one_Ernst_limit_and_enter_its_true_compact_projective_body
      D W write f₀ eH bH cH m N d m₀ N₀ dp
      (fun z hz=>⟨(f₀b z hz).1,(f₀b z hz).2.trans (le_max_left _ _),
        (base z hz).2.2.2.1.trans (le_max_right _ _),(base z hz).2.2.2.2.1.trans (le_max_right _ _),
        (base z hz).2.2.2.2.2.trans (le_max_right _ _)⟩) (by
        intro a ha z hz
        have R := pay a ⟨ha.1,ha.2.trans_le dδ⟩ z hz
        have A : L*a≤N*a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha.1.le
        have B : C*a≤N*a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.1.le
        exact ⟨(err a ha z hz).trans A,R.2.2.2.1.trans B,R.2.2.2.2.1.trans B,R.2.2.2.2.2.trans B⟩)
  have Dδ : d'≤δ := dd'.trans dδ
  let G := fun n=>restMassActualNativeSpacetimeTensorPull (write (ε n)) H.g
  have gconv : TendstoUniformlyOn G G₀ l W := by
    rw [tendstoUniformlyOn_iff_tendsto,Matrix.uniformity]
    simp only [Filter.tendsto_iInf,Filter.tendsto_comap_iff]
    intro i j
    exact tendstoUniformlyOn_iff_tendsto.mp (small_native_physical_scale_linear_norm_error l W ε ec ep
      (fun n z=>G n z i j) (fun z=>G₀ z i j) δ C δp Cn (fun n hn z hz=>by
        rw [Real.norm_eq_abs]
        exact (pay (ε n) hn z hz).2.2.1 i j))
  let J := |α| * ‖κ • eAxis (0:Ix4)‖
  have J₀ : 0≤J := by unfold J;positivity
  have jread (a : ℝ) (ha : a∈Ioo (0:ℝ) δ) (z : E) (hz : z∈W) :
      ‖T a z-α • Y z‖=J*a := by
    change ‖α • Tε a z-α • Y z‖=_
    rw [←smul_sub,(pay a ha z hz).2.1,←smul_smul a κ,norm_smul α,norm_smul a,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha.1.le]
    unfold J
    ring
  have tconv : TendstoUniformlyOn (fun n=>T (ε n)) (fun z=>α • Y z) l W :=
    small_native_physical_scale_linear_norm_error l W ε ec ep _ _ δ J δp J₀
      (fun n hn z hz=>(jread (ε n) hn z hz).le)
  have uconv : TendstoUniformlyOn (fun n=>U (ε n)) U₀ l W :=
    small_native_physical_scale_linear_norm_error l W ε ec ep _ _ d' Uerr dp' Un
      (fun n hn z hz=>(ex (ε n) hn z hz).1)
  refine ⟨(fun V hV=>tendsto_diag.eventually ((gconv.prodMk
    (fun U' hU'=>tendsto_diag.eventually ((tconv.prodMk uconv) U' hU'))) V hV)),?_,?_⟩
  · intro z hz
    change (1:ℝ)/2≤(1-f₀ z+(α*eH z)^2+(α*bH z)^2)/2
    linarith only [(f₀b z hz).1,sq_nonneg (α*eH z),sq_nonneg (α*bH z)]
  · let bound := max K (J+|α| * B)
    refine ⟨bound,K₀.trans (le_max_left _ _),?_⟩
    filter_upwards [small_native_physical_scale_eventually_in_positive_interval l ε ec ep (lt_min dp' zero_lt_one)] with n hn
    intro z hz
    have hp : ε n∈Ioo (0:ℝ) d' := ⟨hn.1,hn.2.trans_le (min_le_left _ _)⟩
    have hδ : ε n∈Ioo (0:ℝ) δ := ⟨hn.1,hp.2.trans_le Dδ⟩
    have le1 : ε n≤1 := hn.2.le.trans (min_le_right _ _)
    obtain ⟨_,ph,q,body⟩ := ex (ε n) hp z hz
    have book := body 0 (by simp)
    have tA : ‖T (ε n) z‖≤J+|α| * B := by
      calc
        _=‖(T (ε n) z-α • Y z)+α • Y z‖ := by rw [sub_add_cancel]
        _≤‖T (ε n) z-α • Y z‖+‖α • Y z‖ := norm_add_le _ _
        _≤J+|α| * B := by
          rw [jread (ε n) hδ z hz,norm_smul,Real.norm_eq_abs]
          exact add_le_add ((mul_le_mul_of_nonneg_left le1 J₀).trans_eq (mul_one _))
            (mul_le_mul_of_nonneg_left (base z hz).1 (abs_nonneg _))
    refine ⟨tA.trans (le_max_right _ _),book.2.2.1.trans (le_max_left _ _),
      ph.trans (le_max_left _ _),book.2.2.2,q,?_⟩
    let f : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel (write (ε n)) z
    have exactT : f (Tε (ε n) z)=H.T (write (ε n) z) := (pay (ε n) hδ z hz).1
    change f (α • Tε (ε n) z)=_
    exact (f.map_smul α (Tε (ε n) z)).trans (congrArg (fun y : E=>α • y) exactT)

#print axioms the_same_all_real_time_original_metric_generator_and_ADM_potential_rows_give_the_joint_uniform_Ernst_ambient_limit_and_late_projective_margins

end
end EMClassification.Tod3.C30RSeatFlux
