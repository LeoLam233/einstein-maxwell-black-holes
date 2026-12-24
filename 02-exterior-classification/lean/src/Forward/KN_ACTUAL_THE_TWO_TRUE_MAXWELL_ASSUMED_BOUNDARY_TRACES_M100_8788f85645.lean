import TOD2_FORWARD_KN_ACTUAL_REAL_ONE_OR_TWO_ORIENTED_DEFINING_FACES_WITH_A_COMMON_INWARD_TRANSVERSE_VECTOR_PRODUCE_A_SINGLE_FIXED_PHYSICAL_TRANSLAT_HEE86B65083_M99
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
local notation "E" => SpaceTimeModel
local notation "L" => (E→L[ℝ]ℝ)

theorem kn_actual_the_original_electric_magnetic_and_corrected_twist_potentials_have_simultaneous_smooth_one_sided_representatives_in_one_true_open_collar_of_the_marked_finite_face_without_prescribing_any_of_their_values_on_the_boundary
    {m:ℕ} (U:Set E) (oU:IsOpen U) (p v:E) (hp:p∈U) (a:Fin m→E→ℝ)
    (sm:∀i,ContDiffOn ℝ ∞ (a i) U) (az:∀i,a i p=0) (into:∀i,0<fderiv ℝ (a i) p v)
    (e b omRow:E→L) (eS:ContDiffOn ℝ ∞ e U) (bS:ContDiffOn ℝ ∞ b U) (omRowS:ContDiffOn ℝ ∞ omRow U)
    (P B Ψ:E→ℝ):
    let V: Set E:={x|x∈U ∧ ∀i,0<a i x}
    (∀x∈V,HasFDerivAt P (e x) x)→(∀x∈V,HasFDerivAt B (b x) x)→
    (∀x∈V,HasFDerivAt Ψ (omRow x-(2:ℝ) • (P x • b x-B x • e x)) x)→
    ∃W:Set E,∃P₁ B₁ Ψ₁:E→ℝ,IsOpen W ∧ p∈W ∧ W⊆U ∧
      ContDiffOn ℝ ∞ P₁ W ∧ ContDiffOn ℝ ∞ B₁ W ∧ ContDiffOn ℝ ∞ Ψ₁ W ∧
      Set.EqOn P₁ P (W∩V) ∧ Set.EqOn B₁ B (W∩V) ∧ Set.EqOn Ψ₁ Ψ (W∩V) ∧
      ∀x∈W∩V,fderiv ℝ P₁ x=e x ∧ fderiv ℝ B₁ x=b x ∧
        fderiv ℝ Ψ₁ x=omRow x-(2:ℝ) • (P₁ x • b x-B₁ x • e x):=by
  intro V dP dB dΨ
  obtain ⟨oV,W,w,oW,pW,far,strip,side⟩:=
    kn_actual_finitely_many_true_smooth_defining_heights_with_one_strictly_inward_direction_produce_an_open_neighborhood_of_their_common_event_and_a_single_fixed_inward_translation_for_all_points_of_the_same_chamber U oU p v hp a sm az into
  let P₁:=knActualOneSidedPotentialByInwardTranslation P e w
  let B₁:=knActualOneSidedPotentialByInwardTranslation B b w
  obtain ⟨PS,PE,PD⟩:=kn_actual_any_one_sided_original_potential_with_a_smooth_ambient_differential_extends_by_its_true_primitive_values_across_a_fixed_physical_inward_collar_without_any_assumed_boundary_trace U V W oU oV oW (fun _ h=>h.1) P e w eS dP far strip side
  obtain ⟨BS,BE,BD⟩:=kn_actual_any_one_sided_original_potential_with_a_smooth_ambient_differential_extends_by_its_true_primitive_values_across_a_fixed_physical_inward_collar_without_any_assumed_boundary_trace U V W oU oV oW (fun _ h=>h.1) B b w bS dB far strip side
  let U':=W∩U
  let V': Set E:={x|x∈U' ∧ ∀i,0<a i x}
  have o':IsOpen U':=oW.inter oU
  have q:U'⊆U:=inter_subset_right
  have qW:U'⊆W:=inter_subset_left
  obtain ⟨oV',W',w',oW',pW',far',strip',side'⟩:=
    kn_actual_finitely_many_true_smooth_defining_heights_with_one_strictly_inward_direction_produce_an_open_neighborhood_of_their_common_event_and_a_single_fixed_inward_translation_for_all_points_of_the_same_chamber U' o' p v ⟨pW,hp⟩ a (fun i=>(sm i).mono q) az into
  let D:E→L:=fun x=>omRow x-(2:ℝ) • (P₁ x • b x-B₁ x • e x)
  have Ds:ContDiffOn ℝ ∞ D U':=(omRowS.mono q).sub (((PS.mono qW).smul (bS.mono q)).sub ((BS.mono qW).smul (eS.mono q)) |>.const_smul (2:ℝ))
  have reg(x:E) (hx:x∈V'):HasFDerivAt Ψ (D x) x:=by
    have y:x∈W∩V:=⟨hx.1.1,hx.1.2,hx.2⟩
    change HasFDerivAt Ψ (omRow x-(2:ℝ) • (P₁ x • b x-B₁ x • e x)) x
    rw [show P₁ x=P x from PE y,show B₁ x=B x from BE y]
    exact dΨ x y.2
  let Ψ₁:=knActualOneSidedPotentialByInwardTranslation Ψ D w'
  obtain ⟨ψS,ψE,ψD⟩:=kn_actual_any_one_sided_original_potential_with_a_smooth_ambient_differential_extends_by_its_true_primitive_values_across_a_fixed_physical_inward_collar_without_any_assumed_boundary_trace U' V' W' o' oV' oW' (fun _ h=>h.1) Ψ D w' Ds reg far' strip' side'
  have inc:W'⊆U':=by
    intro x hx
    simpa only [zero_smul,add_zero] using strip' x hx 0 ⟨le_rfl,zero_le_one⟩
  have iw:W'⊆W:=inc.trans qW
  have extV:W'∩V⊆W'∩V':=fun _ hx=>⟨hx.1,inc hx.1,hx.2.2⟩
  have old:W'∩V⊆W∩V:=fun _ hx=>⟨iw hx.1,hx.2⟩
  exact ⟨W',P₁,B₁,Ψ₁,oW',pW',inc.trans q,PS.mono iw,BS.mono iw,ψS,PE.mono old,BE.mono old,ψE.mono extV,
    fun x hx=>⟨PD x (old hx),BD x (old hx),ψD x (extV hx)⟩⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_electric_magnetic_and_corrected_twist_potentials_have_simultaneous_smooth_one_sided_representatives_in_one_true_open_collar_of_the_marked_finite_face_without_prescribing_any_of_their_values_on_the_boundary
