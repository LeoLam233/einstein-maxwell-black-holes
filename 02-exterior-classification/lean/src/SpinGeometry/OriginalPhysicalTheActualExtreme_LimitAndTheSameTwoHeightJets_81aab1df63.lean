import C30RSeatSpin.OriginalPhysicalTheVanishingActualFixedAlphaHeightPaysItsOwnOriginalGraphPressureAndAmbientInverseR3
import C30RSeatSpin.OriginalPhysicalTheSameCompactPositiveCylindricalLimitPaysUniformBoundsForTheActualScaledMetricAndItsInverseR4
import C30RSeatSpin.OriginalPhysicalTheLiteralClockFreeFixedAlphaGraphUsesItsOwnAmbientTimeMarginAndOnlyItsTwoTrueHeightJetsR3

/-! The true moving graph inherits both the Lorentzian time margin and
the inverse spatial bound from its own compact zero-height limit. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford Recovery StationaryRicci ChartCovariance StationaryTransform
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "Y" => SpaceModel
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace Y S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_true_fixed_alpha_physical_final_graphs_get_uniform_intrinsic_curvature_from_their_timelike_limit_and_original_two_height_jets
    {I : Type*} (l : Filter I)
    (K W : Set Y) (B : Set X) (Kc : IsCompact K) (Wk : W⊆interior K)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen)
    (u : I→Y→ℝ) (s : I→Y→M) (write : I→X→M) (t : I→X→X)
    (O : I→Set Y) (V : I→Set X)
    (G₀ : Cov2) (G₀c : ContinuousOn G₀ B) (G₀neg : ∀z∈B,(G₀ z).det<0)
    (visit₀ : MapsTo (actualGraphTiltedRepackImmersion (fun _=>0)) K (interior B))
    (time₀ : ∀x∈K,G₀ (actualGraphTiltedRepackImmersion (fun _=>0) x) 0 0<0)
    (moving₀ : TendstoUniformlyOn (fun n=>actualGraphTiltedRepackImmersion (u n))
      (actualGraphTiltedRepackImmersion (fun _=>0)) l K)
    (positive₀ : ∀x∈K,0<(c30rTod5NativeScaledInducedMetric G₀ (fun _=>0) x).det)
    (u₀ : TendstoUniformlyOn u (fun _=>0) l K)
    (du₀ : TendstoUniformlyOn (fun n=>fderiv ℝ (u n)) (fun _=>0) l K)
    (C L : ℝ) (Cn : 0≤C) (Ln : 0≤L) :
    letI : ChartedSpace Y Q := H.actualOrbitChartedSpace
    let im := fun n=>actualGraphTiltedRepackImmersion (u n)
    let U := fun n z=>(1-knActualRawPhysicalMarkedErnst H D (write n z))/2
    let G := fun n=>actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull (write n) H.g) (t n) (U n)
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let h := fun n=>restMassActualNativeSpatialSectionPull (s n) g
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    TendstoUniformlyOn G G₀ l B →
    (∀ᶠ n in l,∀z∈B,(G n z).transpose=G n z) →
    (∀ᶠ n in l,∀z∈B,∀i j,let f:=fun w=>G n w i j;
      |f z|≤C ∧ ‖fderiv ℝ f z‖≤C ∧ ‖fderiv ℝ (fderiv ℝ f) z‖≤C) →
    (∀ᶠ n in l,∀x∈K,∀i,let f:=fun y=>normCutSpatialPartial (u n) y i;
      |f x|≤L ∧ ∀j,|normCutSpatialPartial f x j|≤L) →
    (∀ᶠ n in l,IsOpen (O n) ∧ IsOpen (V n) ∧ K⊆O n ∧ B⊆V n ∧
      ContDiffOn ℝ ∞ (u n) (O n) ∧ ContMDiffOn NativeSpaceModel STModel ∞ (s n) (O n) ∧
      ContMDiffOn NativeSpaceTimeModel STModel ∞ (write n) (V n) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>G n z i j) (V n)) ∧
      EqOn (s n) (write n ∘ im n) (O n) ∧
      (∀x∈O n,∃q,s n x=(σ q).val) ∧
      (∀z∈V n,mfderiv NativeSpaceTimeModel STModel (write n) z (t n z)=D.a⁻¹ • H.T (write n z)) ∧
      (∀x∈O n,U n (im n x)≠0 ∧ 1+H.g (s n x) (D.a⁻¹ • H.T (s n x)) (D.a⁻¹ • H.T (s n x))≠0) ∧
      (∀x∈O n,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (h n x) v)) →
    ∃A≥0,∀ᶠ n in l,∀x∈W,|actualNativeFullScalarCurvature (h n) x|≤A := by
  letI : ChartedSpace Y Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro im U G g h sec sm glm gsym Gj uj phys
  by_cases KN : K.Nonempty
  swap
  · exact ⟨0,le_rfl,Filter.Eventually.of_forall (fun _ x hx=>(KN ⟨x,interior_subset (Wk hx)⟩).elim)⟩
  let R := fun x=>actualGraphTiltedRepackImmersion (fun _=>0) x
  let H₀ := c30rTod5NativeScaledInducedMetric G₀ (fun _=>0)
  let J₀ : Y→Matrix Ix4 Ix4 ℝ := G₀ ∘ R
  have Rc : Continuous R :=
    actualAxisRepack.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have Jc : ContinuousOn J₀ K :=
    G₀c.comp Rc.continuousOn (fun x hx=>interior_subset (visit₀ hx))
  obtain ⟨inside,moving⟩ :=
    the_same_old_uniform_ambient_field_limit_is_read_on_the_actual_moving_graph_when_the_late_physical_events_stay_in_its_buffer
      K Kc l im R Rc.continuousOn moving₀ B (interior B)
      isOpen_interior interior_subset visit₀ G G₀ (G₀c.mono interior_subset) glm
  let slot : Matrix Ix4 Ix4 ℝ→ℝ := fun A=> -(A 0 0)
  have slot00 : Continuous (fun A : Matrix Ix4 Ix4 ℝ=>A 0 0) :=
    (continuous_apply (0:Ix4)).comp (continuous_apply (0:Ix4))
  have sc : Continuous slot := slot00.neg
  have pt (x : Y) (hx : x∈K) : 0<slot (J₀ x) := neg_pos.mpr (time₀ x hx)
  obtain ⟨p,hp,pm⟩ := Kc.exists_isMinOn (f:=fun x=>slot (J₀ x)) KN (sc.comp_continuousOn Jc)
  let δ := slot (J₀ p)/2
  have dp : 0<δ := half_pos (pt p hp)
  let Topen := {A : Matrix Ix4 Ix4 ℝ | δ<slot A}
  have Tis : IsOpen Topen := isOpen_lt continuous_const sc
  have Ts : J₀ '' K⊆Topen := by
    rintro _ ⟨x,hx,rfl⟩
    exact (half_lt_self (pt p hp)).trans_le (pm hx)
  obtain ⟨d,dh,_,dread⟩ :=
    lebesgue_number_of_compact_open (Kc.image_of_continuousOn Jc) Tis Ts
  have tprice : ∀ᶠ n in l,∀x∈K,δ≤ -(G n (im n x) 0 0) := by
    filter_upwards [moving d dh] with n near x hx
    exact (show δ<slot (G n (im n x)) from dread (J₀ x) ⟨x,hx,rfl⟩ (near x hx)).le
  obtain ⟨Hc,hlim,_⟩ :=
    the_same_actual_fixed_alpha_heights_and_their_true_lorentzian_limit_pay_their_own_induced_pressure_and_inverse
      l K B Kc u u₀ du₀ G G₀ G₀c G₀neg glm gsym visit₀ positive₀
  let induced := fun n=>c30rTod5NativeScaledInducedMetric (G n) (u n)
  obtain ⟨S₀,d₀,SB,_,Sinv⟩ :=
    the_same_actual_compact_positive_cylinder_limit_supplies_uniform_original_metric_and_inverse_slots_on_every_late_scaled_window
      K Kc l induced H₀ Hc positive₀ hlim
  let Sprice := actualPhysicalOpticalCurvatureTwoJetPrice
    (actualFixedAlphaOpticalCurvatureTwoJetScale δ (originalFixedAlphaClockFreeRestrictionJetScale C L S₀))
  refine ⟨max Sprice 0,le_max_right _ _,?_⟩
  filter_upwards [phys,Gj,uj,gsym,inside,tprice,Sinv] with n raw ag ah gsy vis neg inv
  obtain ⟨oo,vo,KO,BV,us,ss,ws,gs,same,onSec,tv,den,pp⟩ := raw
  let V' := V n ∩ interior B
  let O' := (O n ∩ interior K) ∩ (im n) ⁻¹' V'
  have Vopen : IsOpen V' := vo.inter isOpen_interior
  have Vsub : V'⊆V n := fun _ hz=>hz.1
  have VB : V'⊆B := fun _ hz=>interior_subset hz.2
  have Osub : O'⊆O n := fun _ hx=>hx.1.1
  have OK : O'⊆K := fun _ hx=>interior_subset hx.1.2
  have imS : ContDiffOn ℝ ∞ (im n) (O n) :=
    actualAxisRepack.symm.toContinuousLinearMap.contDiff.comp_contDiffOn (us.prodMk contDiffOn_id)
  have Oopen : IsOpen O' :=
    (imS.continuousOn.mono inter_subset_left).isOpen_inter_preimage (oo.inter isOpen_interior) Vopen
  have Wsub : W⊆O' := by
    intro x hx
    have Kx : x∈K := interior_subset (Wk hx)
    have event := vis Kx
    exact ⟨⟨KO Kx,Wk hx⟩,⟨BV (interior_subset event),event⟩⟩
  have out :=
    the_true_original_clock_free_graph_pays_its_own_physical_induced_curvature_on_the_fixed_alpha_room_from_the_two_actual_height_jets
      D σ (s n) (write n) (t n) (u n) O' V' Oopen Vopen sec sm
      (us.mono Osub) (ss.mono Osub) (ws.mono Vsub) (fun _ hx=>hx.2)
      (fun _ hx=>same (Osub hx)) (fun x hx=>onSec x (Osub hx))
      (fun z hz=>tv z (Vsub hz)) (fun x hx=>den x (Osub hx))
      (fun i j=>(gs i j).mono Vsub) C L S₀ δ Cn Ln SB.le dp
      (fun z hz=>ag z (VB hz)) (fun x hx=>ah x (OK hx))
      (fun x hx=>⟨gsy (im n x) (VB hx.2),neg x (OK hx)⟩)
      (fun x hx i j=>((inv x (OK hx)).2.1 i j).2) (fun x hx=>pp x (Osub hx))
  intro x hx
  exact (out.2 x (Wsub hx)).trans (le_max_left _ _)

#print axioms the_same_true_fixed_alpha_physical_final_graphs_get_uniform_intrinsic_curvature_from_their_timelike_limit_and_original_two_height_jets
end
end EMClassification.Tod3.C30RSeatFlux
