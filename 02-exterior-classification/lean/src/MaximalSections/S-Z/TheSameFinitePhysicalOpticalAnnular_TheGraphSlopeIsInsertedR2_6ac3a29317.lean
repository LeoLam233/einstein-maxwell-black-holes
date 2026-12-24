import TOD4_TOD5_GRAPH_ACTUAL_RAW_ORBIT_AFFINE_SLOTS_SMOOTH_TRUE_PRESSURE_PREPROCESSING_R2
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_TRUE_JOINT_TENSOR_LIPSCHITZ

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

/-- The genuine primitive coefficient data have one absolute amplitude,
but the growing reciprocal lapse is reconstructed from the same
scaled positive orbit row. The slope remains an independent input. -/
abbrev C30RTod5ActualAnnularPrimitive :=
  ((Ix3→Ix3→ℝ)×((ℝ×ℝ)×ℝ)) × ((Ix3→ℝ)×(Ix3→ℝ))

def c30rTod5AnnularPrimitiveGamma (z:C30RTod5ActualAnnularPrimitive):Matrix Ix3 Ix3 ℝ:=
  Matrix.of z.1.1

def c30rTod5AnnularPrimitiveLambda (z:C30RTod5ActualAnnularPrimitive):ℝ:=
  z.1.2.2*Real.sqrt (z.1.1 0 0/z.1.2.1.1)

def c30rTod5ActualAnnularPrimitiveRead (z:C30RTod5ActualAnnularPrimitive):ActualOuterAnnularPressureData:=
  actualOuterSameNativePressureData (c30rTod5AnnularPrimitiveGamma z) (c30rTod5AnnularPrimitiveLambda z)
    z.1.2.1.2 z.2.1 z.2.2

theorem c30rTod5_the_genuine_primitive_optical_annulus_has_its_smooth_measured_pressure_preprocessing :
    let g:=c30rTod5AnnularPrimitiveGamma
    let O:={z | 0<(g z).det ∧ 0<z.1.1 0 0 ∧ 0<z.1.2.1.1}
    ContDiff ℝ ∞ (fun z=>(g z).det) ∧ IsOpen O ∧
      ContDiffOn ℝ ∞ c30rTod5ActualAnnularPrimitiveRead O:=by
  intro g O
  have gt(i j:Ix3):ContDiff ℝ ∞ (fun z=>g z i j):=by
    change ContDiff ℝ ∞ (fun z:C30RTod5ActualAnnularPrimitive=>z.1.1 i j)
    let Pi:(Ix3→Ix3→ℝ)→L[ℝ](Ix3→ℝ):=ContinuousLinearMap.proj i
    let Pj:(Ix3→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
    exact ((Pj.comp Pi).contDiff.comp contDiff_fst.fst)
  have aS:ContDiff ℝ ∞ (fun z:C30RTod5ActualAnnularPrimitive=>z.1.2.1.1):=contDiff_fst.snd.fst.fst
  have sS:ContDiff ℝ ∞ (fun z:C30RTod5ActualAnnularPrimitive=>z.1.2.1.2):=contDiff_fst.snd.fst.snd
  have ellS:ContDiff ℝ ∞ (fun z:C30RTod5ActualAnnularPrimitive=>z.1.2.2):=contDiff_fst.snd.snd
  have detC:ContDiff ℝ ∞ (fun z=>(g z).det):=
    contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ g (fun i j=>(gt i j).contDiffOn))
  have Oo:IsOpen O:=(isOpen_lt continuous_const detC.continuous).inter
    ((isOpen_lt continuous_const (gt 0 0).continuous).inter (isOpen_lt continuous_const aS.continuous))
  have J:ContDiffOn ℝ ∞ (fun z i j=>((g z)⁻¹) i j) O:=by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    exact actualMatrix_inverse_coefficient_contDiffOn O g (fun i j=>(gt i j).contDiffOn)
      (fun z hz=>(show 0<(g z).det from hz.1).ne') i j
  have D:ContDiffOn ℝ ∞ (fun z=>Real.sqrt ((g z).det)) O:=
    detC.contDiffOn.sqrt (fun z hz=>(show 0<(g z).det from hz.1).ne')
  have L:ContDiffOn ℝ ∞ c30rTod5AnnularPrimitiveLambda O:=by
    exact ellS.contDiffOn.mul ((((gt 0 0).contDiffOn).div aS.contDiffOn
      (fun z hz=>(show 0<z.1.2.1.1 from hz.2.2).ne')).sqrt
        (fun z hz=>(div_pos hz.2.1 hz.2.2).ne'))
  exact ⟨detC,Oo,((J.prodMk D).prodMk (L.prodMk sS.contDiffOn)).prodMk contDiff_snd.contDiffOn⟩

/-- Finitely many genuine mixed physical/slopes Fréchet jets of the
real pressure are bounded from the same primitive joint family on
one compact parameter chamber bounded away from its true singularities. -/
theorem c30rTod5_the_actual_optical_primitive_family_has_one_joint_two_jet_bound_in_its_true_pressure_room
    {I E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (P:I→E→C30RTod5ActualAnnularPrimitive)(U:Set E)(Uo:IsOpen U)
    (R d D:ℝ)(dp:0<d)(D1:1≤D)
    (S:∀a,ContDiffOn ℝ ∞ (P a) U)
    (V:∀a x,x∈U→let z:=P a x
      ‖z‖≤R ∧ d≤(c30rTod5AnnularPrimitiveGamma z).det ∧
      d≤z.1.1 0 0 ∧ d≤z.1.2.1.1 ∧
      d≤1-actualOuterPressureDataNormSquare (c30rTod5ActualAnnularPrimitiveRead z))
    (B:∀a x,x∈U→∀n:ℕ,1≤n→n≤2→‖iteratedFDeriv ℝ n (P a) x‖≤D^n):
    let F:=fun a i=>actualOuterPressureDataRow i∘c30rTod5ActualAnnularPrimitiveRead∘P a
    ∃ C≥0,(∀a i,ContDiffOn ℝ ∞ (F a i) U) ∧ ∀a i x,x∈U→
      ‖fderiv ℝ (F a i) x‖≤C ∧ ‖iteratedFDeriv ℝ 2 (F a i) x‖≤C:=by
  intro F
  let g:=c30rTod5AnnularPrimitiveGamma
  let Q:=c30rTod5ActualAnnularPrimitiveRead
  let Ω:={z | 0<(g z).det ∧ 0<z.1.1 0 0 ∧ 0<z.1.2.1.1}
  let Z:={z | 0<1-actualOuterPressureDataNormSquare z}
  let O:=Ω∩Q ⁻¹' Z
  obtain ⟨dS,Ωo,QS⟩:=c30rTod5_the_genuine_primitive_optical_annulus_has_its_smooth_measured_pressure_preprocessing
  obtain ⟨R0,Zo,RS⟩:=actualOuter_parameter_pressure_room_has_true_smooth_rows
  have Oo:IsOpen O:=QS.continuousOn.isOpen_inter_preimage Ωo Zo
  let W:=closedBall (0:C30RTod5ActualAnnularPrimitive) R∩{z | d≤(g z).det}∩
    {z | d≤z.1.1 0 0}∩{z | d≤z.1.2.1.1}
  have Ws:W⊆Ω:=fun z hz=>⟨dp.trans_le hz.1.1.2,dp.trans_le hz.1.2,dp.trans_le hz.2⟩
  have g00:Continuous (fun z:C30RTod5ActualAnnularPrimitive=>z.1.1 0 0):=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_fst.fst)
  have ac:Continuous (fun z:C30RTod5ActualAnnularPrimitive=>z.1.2.1.1):=continuous_fst.snd.fst.fst
  have Wc:IsCompact W:=(((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const dS.continuous)).inter_right
    (isClosed_le continuous_const g00)).inter_right (isClosed_le continuous_const ac)
  let p:=fun z=>1-actualOuterPressureDataNormSquare (Q z)
  have pc:ContinuousOn p W:=continuousOn_const.sub (R0.continuous.continuousOn.comp
    (QS.continuousOn.mono Ws) (fun _ _=>mem_univ _))
  let K:=W∩{z | d≤p z}
  have Kc:IsCompact K:=by
    let _ : CompactSpace W := isCompact_iff_compactSpace.mp Wc
    let S₁:Set W:={z | d≤p z.val}
    have h:Continuous (fun z:W=>p z.val):=continuousOn_iff_continuous_domRestrict.mp pc
    have c:IsCompact S₁:=(isClosed_le continuous_const h).isCompact
    have E:K=(Subtype.val:W→C30RTod5ActualAnnularPrimitive) '' S₁:=by
      ext z
      constructor
      · intro h;exact ⟨⟨z,h.1⟩,h.2,rfl⟩
      · rintro ⟨y,h,rfl⟩;exact ⟨y.2,h⟩
    rw [E]
    exact c.image continuous_subtype_val
  have Ko:K⊆O:=fun _ z=>⟨Ws z.1,dp.trans_le z.2⟩
  have vk(a:I):MapsTo (P a) U K:=by
    intro x hx
    obtain ⟨b,m,s,t,d⟩:=V a x hx
    refine ⟨⟨⟨⟨?_,m⟩,s⟩,t⟩,d⟩
    rw [mem_closedBall,dist_zero_right]
    exact b
  let G:=fun i=>actualOuterPressureDataRow i∘Q
  have GS(i:Ix3):ContDiffOn ℝ ∞ (G i) O:=
    (RS i).comp (QS.mono inter_subset_left) (fun _ h=>h.2)
  have FS(a:I)(i:Ix3):ContDiffOn ℝ ∞ (F a i) U:=(GS i).comp (S a) ((vk a).mono_right Ko)
  choose A Ap Kjet using fun i:Ix3=>
    actualOuter_native_compact_parameter_image_pays_true_composite_jets P (G i) U O K
      Uo Oo Kc Ko (GS i) S vk D 2 B
  let C:=2*D^2*(∑i:Ix3,A i)
  have Ac:0≤∑i:Ix3,A i:=Finset.sum_nonneg (fun i _=>(Ap i).le)
  have C0:0≤C:=by dsimp only [C];positivity
  refine ⟨C,C0,FS,fun a i x hx=>?_⟩
  have sumA:A i≤∑j:Ix3,A j:=Finset.single_le_sum (fun j _=>(Ap j).le) (Finset.mem_univ i)
  have F1:=Kjet i a x hx 1 (by norm_num)
  have F2:=Kjet i a x hx 2 (by norm_num)
  have a1:‖fderiv ℝ (F a i) x‖≤C:=by
    norm_num at F1
    refine F1.trans ?_
    dsimp only [C]
    have d0:0≤D:=zero_le_one.trans D1
    have d2:D≤D^2:=by nlinarith only [mul_nonneg d0 (sub_nonneg.mpr D1)]
    have aq:0≤∑j:Ix3,A j:=Finset.sum_nonneg (fun j _=>(Ap j).le)
    calc
      _ ≤ (∑j:Ix3,A j)*D:=mul_le_mul_of_nonneg_right sumA d0
      _ ≤ (∑j:Ix3,A j)*D^2:=mul_le_mul_of_nonneg_left d2 aq
      _ ≤ _ := by nlinarith only [mul_nonneg aq (sq_nonneg D)]
  refine ⟨a1,?_⟩
  norm_num at F2
  exact F2.trans (by dsimp only [C];nlinarith only [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr sumA)])

#print axioms c30rTod5_the_genuine_primitive_optical_annulus_has_its_smooth_measured_pressure_preprocessing
#print axioms c30rTod5_the_actual_optical_primitive_family_has_one_joint_two_jet_bound_in_its_true_pressure_room
end
end EMClassification.Tod4

