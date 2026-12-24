import C30RTod5TheSameOriginalOpticalAnnuliHaveAllFiniteJetsAfterOneFixedTrueTailBeforeChoosingAWord
import C30RTod5TheTrueAnnularCoefficientSlotsAndAnIndependentTrialSlopeGiveOneLiteralJointPrimitiveJetR3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
local notation "V" => SpaceModel
local notation "U" => (C30RTod5OpticalAnnularSlots→ℝ)
local notation "P" => C30RTod5ActualAnnularPrimitive

/-- The same physical preliminary packet with its already measured
three slopes, rather than an independent slope variable. -/
def c30rTod5WireMeasuredOpticalAnnulus : U×(ℝ×(Ix3→ℝ))→L[ℝ]P :=
  let A:U×(ℝ×(Ix3→ℝ))→L[ℝ]U:=ContinuousLinearMap.fst ℝ _ _
  let B:U×(ℝ×(Ix3→ℝ))→L[ℝ](ℝ×(Ix3→ℝ)):=ContinuousLinearMap.snd ℝ _ _
  let γ:=ContinuousLinearMap.pi (fun i:Ix3=>ContinuousLinearMap.pi (fun j:Ix3=>
    (ContinuousLinearMap.proj (.inl (i,j))).comp A))
  let q:U×(ℝ×(Ix3→ℝ))→L[ℝ]ℝ:=(ContinuousLinearMap.proj (.inr (.inl 0))).comp A
  let s:U×(ℝ×(Ix3→ℝ))→L[ℝ]ℝ:=(ContinuousLinearMap.proj (.inr (.inl 1))).comp A
  let amp:U×(ℝ×(Ix3→ℝ))→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ _ _).comp B
  let θ:=(1/4:ℝ) • ContinuousLinearMap.pi (fun i:Ix3=>
      (ContinuousLinearMap.proj (.inr (.inr i))).comp A)
  let p:U×(ℝ×(Ix3→ℝ))→L[ℝ](Ix3→ℝ):=(ContinuousLinearMap.snd ℝ _ _).comp B
  (γ.prod ((q.prod s).prod amp)).prod (θ.prod p)

def c30rTod5OpticalAnnularAmplitude (x:V):ℝ:=‖x‖^(-(1/2):ℝ)
def c30rTod5OpticalAnnularSlopeMultiplier (x:V):ℝ:=‖x‖^(3/2:ℝ)/4

def c30rTod5LiteralMeasuredOpticalAnnularPrimitive
    (γ:SpatialCov2)(a s:V→ℝ)(θ p:V→Ix3→ℝ)(x y:V):P:=
  c30rTod5WireMeasuredOpticalAnnulus
    (c30rTod5ReadScaledAnnularOpticalField γ a s θ x y,c30rTod5OpticalAnnularAmplitude x,
      c30rTod5OpticalAnnularSlopeMultiplier x • p (actualGraphOuterDilation x (‖x‖/4) y))

theorem c30rTod5_the_literal_measured_optical_annular_primitive_has_exactly_its_original_six_slots
    (γ:SpatialCov2)(a s:V→ℝ)(θ p:V→Ix3→ℝ)(x y:V):
    let z:=actualGraphOuterDilation x (‖x‖/4) y
    let c:=c30rTod5OpticalAnnularSlopeMultiplier x
    c30rTod5LiteralMeasuredOpticalAnnularPrimitive γ a s θ p x y=
      (((fun i j=>γ z i j),(((‖x‖/4)^2*a z,s z),c30rTod5OpticalAnnularAmplitude x)),
        (c • θ z,c • p z)):=by
  intro z c
  have θeq:(fun i:Ix3=>(1/4:ℝ)*(‖x‖^(3/2:ℝ)*θ z i))=c • θ z:=by
    funext i
    change (1/4:ℝ)*(‖x‖^(3/2:ℝ)*θ z i)= (‖x‖^(3/2:ℝ)/4)*θ z i
    ring
  change (((fun i j=>γ z i j),(((‖x‖/4)^2*a z,s z),c30rTod5OpticalAnnularAmplitude x)),
    ((fun i:Ix3=>(1/4:ℝ)*(‖x‖^(3/2:ℝ)*θ z i)),c • p z))=_
  rw [θeq]

theorem c30rTod5_the_literal_optical_packet_with_its_measured_graph_slope_has_all_jets_on_one_fixed_true_annulus
    (γ:SpatialCov2)(a s:V→ℝ)(θ p:V→Ix3→ℝ)(R:ℝ)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight)
    (as:ContDiffOn ℝ ∞ a (restActualExteriorOpen R))
    (ar:actualOuterAllCartesianWeightedRates a 2 actualOuterPureWeight)
    (ss:ContDiffOn ℝ ∞ s (restActualExteriorOpen R))
    (sr:actualOuterAllCartesianWeightedRates s 0 actualOuterPureWeight)
    (ts:∀i,ContDiffOn ℝ ∞ (fun x=>θ x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>θ x i) 2 actualOuterLogWeight)
    (ps:∀i,ContDiffOn ℝ ∞ (fun x=>p x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>p x i) 2 actualOuterPureWeight):
    ∃ T≥max 1 (2*R), ∀N:ℕ, ∃ C≥0, ∀x:V,T<‖x‖→
      let F:=c30rTod5LiteralMeasuredOpticalAnnularPrimitive γ a s θ p x
      ContDiffOn ℝ ∞ F (ball (0:V) 2) ∧
        ∀y∈ball (0:V) 2,∀n≤N,‖iteratedFDeriv ℝ n F y‖≤C:=by
  classical
  obtain ⟨Tf,T2,field⟩:=
    c30rTod5_the_same_four_original_optical_fields_keep_all_orders_after_one_fixed_annular_tail_start
      γ a s θ R gs as ar ss sr ts
  let W:=max 2 (R+1)
  have W2:2≤W:=le_max_left _ _
  have RW:R<W:=(lt_add_one _).trans_le (le_max_right _ _)
  let T:=max Tf (2*W)
  have T1:1≤T:=(by norm_num:(1:ℝ)≤2).trans (T2.trans (le_max_left _ _))
  have Tr:2*R≤T:=(mul_le_mul_of_nonneg_left RW.le (by norm_num)).trans (le_max_right _ _)
  have weight:∀z:V,W<‖z‖→1≤actualOuterPureWeight z ∧
      actualOuterPureWeight z≤‖z‖^((2:ℝ)-3/2):=by
    intro z hz
    change 1≤(1:ℝ) ∧ 1≤‖z‖^((2:ℝ)-3/2)
    exact ⟨le_rfl,Real.one_le_rpow ((by norm_num:(1:ℝ)≤2).trans (W2.trans hz.le)) (by norm_num)⟩
  refine ⟨T,max_le T1 Tr,fun N=>?_⟩
  obtain ⟨F,F0,readF⟩:=field N
  choose B B0 price using fun i:Ix3=>
    c30rTod5_the_fixed_amplitude_annular_profiles_keep_every_finite_derivative_order_after_the_one_true_starting_radius
      (fun x=>p x i) actualOuterPureWeight R W (3/2) 2 N (by norm_num) W2 RW
      (ps i).1 (ps i).2 weight
  let Uc:=max 1 (max F (∑i:Ix3,B i))
  have U0:0≤Uc:=zero_le_one.trans (le_max_left _ _)
  let L:=c30rTod5WireMeasuredOpticalAnnulus
  refine ⟨‖L‖*Uc,mul_nonneg (norm_nonneg _) U0,fun x hx=>?_⟩
  let f:=c30rTod5ReadScaledAnnularOpticalField γ a s θ x
  let e:=c30rTod5OpticalAnnularAmplitude x
  let c:=c30rTod5OpticalAnnularSlopeMultiplier x
  let g:=fun y:V=>c • p (actualGraphOuterDilation x (‖x‖/4) y)
  let H:=fun y:V=>(f y,e,g y)
  have r1:1≤‖x‖:=T1.trans hx.le
  have rp:0<‖x‖:=zero_lt_one.trans_le r1
  have ca:|c|≤‖x‖^(3/2:ℝ):=by
    change |‖x‖^(3/2:ℝ)/4|≤_
    have rpos:0<‖x‖^(3/2:ℝ):=Real.rpow_pos_of_pos rp _
    rw [abs_of_pos (div_pos rpos (by norm_num))]
    linarith only [rpos]
  have eq(i:Ix3):=price i x ((le_max_right _ _).trans_lt hx) c ca
  have fs:ContDiffOn ℝ ∞ f (ball (0:V) 2):=(readF x ((le_max_left _ _).trans_lt hx)).1
  have gs':ContDiffOn ℝ ∞ g (ball (0:V) 2):=contDiffOn_pi.2 (fun i=>(eq i).1)
  have HS:ContDiffOn ℝ ∞ H (ball (0:V) 2):=fs.prodMk (contDiffOn_const.prodMk gs')
  refine ⟨L.contDiff.comp_contDiffOn HS,fun y hy n hn=>?_⟩
  have fa:=fs.contDiffAt (isOpen_ball.mem_nhds hy)
  have ga:=gs'.contDiffAt (isOpen_ball.mem_nhds hy)
  have ea:ContDiffAt ℝ ∞ (fun _ :V=>e) y:=contDiffAt_const
  have boundF:‖iteratedFDeriv ℝ n f y‖≤Uc:=
    ((readF x ((le_max_left _ _).trans_lt hx)).2 y hy n hn).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have boundG:‖iteratedFDeriv ℝ n g y‖≤Uc:=actualOuter_uniform_native_finite_slot_jet_budget
    g y n Uc U0 (fun i=>(eq i).1.contDiffAt (isOpen_ball.mem_nhds hy))
    (fun i=>((eq i).2 y hy n hn).trans
      ((Finset.single_le_sum (fun i _=>B0 i) (Finset.mem_univ i)).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  have boundE:‖iteratedFDeriv ℝ n (fun _ :V=>e) y‖≤Uc:=by
    by_cases h:n=0
    · subst n
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      change |‖x‖^(-(1/2):ℝ)|≤Uc
      rw [abs_of_pos (Real.rpow_pos_of_pos rp _)]
      rw [Real.rpow_neg rp.le]
      exact (inv_le_one_of_one_le₀ (Real.one_le_rpow r1 (by norm_num))).trans (le_max_left _ _)
    · rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
      exact U0
  have paid:‖iteratedFDeriv ℝ n H y‖≤Uc:=actualOuter_uniform_native_pair_jet_budget
    f (fun z=>(e,g z)) y n Uc fa (ea.prodMk ga) boundF
    (actualOuter_uniform_native_pair_jet_budget (fun _=>e) g y n Uc ea ga boundE boundG)
  change ‖iteratedFDeriv ℝ n (L∘H) y‖≤‖L‖*Uc
  rw [L.iteratedFDeriv_comp_left (HS.contDiffAt (isOpen_ball.mem_nhds hy)) (i:=n) (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) U0)
  intro m
  change ‖L (iteratedFDeriv ℝ n H y m)‖≤‖L‖*Uc*∏j,‖m j‖
  have hm:0≤∏j:Fin n,‖m j‖:=Finset.prod_nonneg (fun j _=>norm_nonneg _)
  have vbound:‖iteratedFDeriv ℝ n H y m‖≤Uc*∏j:Fin n,‖m j‖:=
    ((iteratedFDeriv ℝ n H y).le_opNorm m).trans (mul_le_mul_of_nonneg_right paid hm)
  calc
    _ ≤ ‖L‖*‖iteratedFDeriv ℝ n H y m‖:=L.le_opNorm _
    _ ≤ ‖L‖*(Uc*∏j:Fin n,‖m j‖):=mul_le_mul_of_nonneg_left vbound (norm_nonneg L)
    _ = _ := by rw [mul_assoc]

#print axioms c30rTod5_the_literal_measured_optical_annular_primitive_has_exactly_its_original_six_slots
#print axioms c30rTod5_the_literal_optical_packet_with_its_measured_graph_slope_has_all_jets_on_one_fixed_true_annulus
end
end EMClassification.Tod4
