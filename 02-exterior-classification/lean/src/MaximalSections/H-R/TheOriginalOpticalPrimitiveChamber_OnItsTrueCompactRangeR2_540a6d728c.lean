import C30RTod5TheSamePhysicalOpticalLorentzFactorHasItsExactVanishingAmplitudeFactorAndAGenuineSmoothRegularRemainder
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_COMPACT_CHAIN_COMPLEX_FACTORS

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "P" => C30RTod5ActualAnnularPrimitive
local notation "Q" => c30rTod5ActualOpticalPrimitiveQ

def c30rTod5OpticalPositiveRawRoom : Set P :=
  {z | 0<(c30rTod5AnnularPrimitiveGamma z).det ∧ 0<z.1.1 0 0 ∧ 0<z.1.2.1.1}

def c30rTod5OpticalPositiveFullRoom : Set P :=
  c30rTod5OpticalPositiveRawRoom ∩ {z | 0<1-Q z}

def c30rTod5OpticalFourRawCompactBox (R d:ℝ) : Set P :=
  closedBall (0:P) R ∩ {z | d≤(c30rTod5AnnularPrimitiveGamma z).det} ∩
    {z | d≤z.1.1 0 0} ∩ {z | d≤z.1.2.1.1}

theorem c30rTod5_the_same_optical_raw_packet_has_a_fixed_compact_normalization_chamber
    (R d:ℝ)(dp:0<d):
    ∃ A≥1, ∃ K:Set P, IsCompact K ∧ K⊆c30rTod5OpticalPositiveFullRoom ∧
      ∀z∈c30rTod5OpticalFourRawCompactBox R d, z.1.2.2^2*A≤1/2→z∈K:=by
  let W:=c30rTod5OpticalFourRawCompactBox R d
  let Ω:=c30rTod5OpticalPositiveRawRoom
  have WS:W⊆Ω:=fun _ z=>⟨dp.trans_le z.1.1.2,dp.trans_le z.1.2,dp.trans_le z.2⟩
  obtain ⟨dS,_,QS⟩:=c30rTod5_the_genuine_primitive_optical_annulus_has_its_smooth_measured_pressure_preprocessing
  obtain ⟨R0,_,_⟩:=actualOuter_parameter_pressure_room_has_true_smooth_rows
  have hQ:ContinuousOn Q Ω:=R0.continuous.continuousOn.comp QS.continuousOn (fun _ _=>mem_univ _)
  have g00:Continuous (fun z:P=>z.1.1 0 0):=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_fst.fst)
  have ac:Continuous (fun z:P=>z.1.2.1.1):=continuous_fst.snd.fst.fst
  have Wc:IsCompact W:=(((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const dS.continuous)).inter_right
    (isClosed_le continuous_const g00)).inter_right (isClosed_le continuous_const ac)
  let U:=c30rTod5UnitAmplitudeInTheSameOpticalSlots
  have un:Continuous U:=
    (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_const)).prodMk continuous_snd
  have um:MapsTo U W Ω:=by
    intro z hz
    change 0<(c30rTod5AnnularPrimitiveGamma z).det ∧ 0<z.1.1 0 0 ∧ 0<z.1.2.1.1
    exact WS hz
  have uq:ContinuousOn (Q∘U) W:=hQ.comp un.continuousOn um
  obtain ⟨B,unitBound⟩:=Wc.exists_bound_of_continuousOn uq
  let A:=max 1 B
  let p: P→ℝ:=fun z=>1-Q z
  have pc:ContinuousOn p W:=continuousOn_const.sub (hQ.mono WS)
  let K:=W∩{z | (1/2:ℝ)≤p z}
  have Kc:IsCompact K:=by
    let _ : CompactSpace W := isCompact_iff_compactSpace.mp Wc
    let S₁:Set W:={z | (1/2:ℝ)≤p z.val}
    have h:Continuous (fun z:W=>p z.val):=continuousOn_iff_continuous_domRestrict.mp pc
    have c:IsCompact S₁:=(isClosed_le continuous_const h).isCompact
    have E:K=(Subtype.val:W→P) '' S₁:=by
      ext z
      constructor
      · intro h;exact ⟨⟨z,h.1⟩,h.2,rfl⟩
      · rintro ⟨y,h,rfl⟩;exact ⟨y.2,h⟩
    rw [E]
    exact c.image continuous_subtype_val
  refine ⟨A,le_max_left _ _,K,Kc,fun _ z=>⟨WS z.1,(by norm_num:(0:ℝ)<1/2).trans_le z.2⟩,?_⟩
  intro z hz small
  refine ⟨hz,?_⟩
  have q:Q (U z)≤A:=(le_abs_self _).trans
    (((by simpa only [Function.comp_apply,Real.norm_eq_abs] using unitBound z hz):
      |Q (U z)|≤B).trans (le_max_right _ _))
  have Qz:Q z≤1/2:=by
    rw [c30rTod5_the_literal_optical_pressure_square_owns_its_exact_quadratic_amplitude_factor]
    exact (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans small
  change (1/2:ℝ)≤1-Q z
  linarith only [Qz]

theorem c30rTod5_all_finite_jets_of_the_same_true_regular_optical_correction_are_paid_on_its_one_compact_chamber
    {I E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (F:I→E→P)(U:Set E)(Uo:IsOpen U)(K:Set P)(Kc:IsCompact K)(KO:K⊆c30rTod5OpticalPositiveFullRoom)
    (fs:∀i,ContDiffOn ℝ ∞ (F i) U)(fm:∀i,MapsTo (F i) U K)
    (j:ℕ)(M:ℝ)(M0:0≤M)
    (fb:∀i x,x∈U→∀n≤j,‖iteratedFDeriv ℝ n (F i) x‖≤M):
    let G:=fun i=>c30rTod5RegularOpticalLorentzCorrection∘F i
    (∀i,ContDiffOn ℝ ∞ (G i) U) ∧ ∃ C≥0,∀i x,x∈U→‖iteratedFDeriv ℝ j (G i) x‖≤C:=by
  intro G
  let D:=max 1 M
  have D1:1≤D:=le_max_left _ _
  have inD(i:I)(x:E)(hx:x∈U)(n:ℕ)(n1:1≤n)(hn:n≤j):
      ‖iteratedFDeriv ℝ n (F i) x‖≤D^n:=(fb i x hx n hn).trans
    ((le_max_right (1:ℝ) M).trans ((pow_one D).symm.trans_le (pow_le_pow_right₀ D1 n1)))
  obtain ⟨Oo,GS⟩:=c30rTod5_the_same_original_optical_primitive_has_a_smooth_regular_Lorentz_correction_on_its_true_positive_room
  obtain ⟨C,Cp,PJ⟩:=actualOuter_native_compact_parameter_image_pays_true_composite_jets
    F c30rTod5RegularOpticalLorentzCorrection U c30rTod5OpticalPositiveFullRoom K Uo Oo Kc KO GS fs fm D j inD
  exact ⟨fun i=>GS.comp (fs i) ((fm i).mono_right KO),j.factorial*C*D^j,by positivity,fun i x hx=>PJ i x hx j le_rfl⟩

#print axioms c30rTod5_the_same_optical_raw_packet_has_a_fixed_compact_normalization_chamber
#print axioms c30rTod5_all_finite_jets_of_the_same_true_regular_optical_correction_are_paid_on_its_one_compact_chamber
end
end EMClassification.Tod4
