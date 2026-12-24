import C30RTod5TheActualUncutCanonicalHarmonicMatrixHasItsOwnGenuineUniformCartesianDerivativeRatesBeforeChoosingAnyMaximalGraphR2
import C30RTod5TheSameActualUnitHarmonicFarPagePaysTheTruePositiveParameterNonlinearOuterCutoffBeforeChoosingAnyAngleR2
import C30RSeatSpin.OriginalPhysicalTheSameUnitHarmonicEndKeepsItsTrueCanonicalFourMatrixUniformlyCloseBeforeThePhysicalGraphIsChosenR2

namespace EMClassification.Tod4
open Set Function Filter Matrix Metric ContinuousLinearMap C30RSeatEnds
open Tod3.Recovery Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- True affine rescaling in one original harmonic Cartesian chart.
There is no prolongation of the fields outside the local open domain. -/
theorem c30rTod5_a_true_cartesian_translation_and_dilation_at_its_own_open_point_keep_the_exact_derivative_norm_price
    (f:SpaceModel→ℝ)(O:Set SpaceModel)(Oo:IsOpen O)(fs:ContDiffOn ℝ ∞ f O)
    (q y:SpaceModel)(r:ℝ)(rp:0≤r)(hy:q+r•y∈O)(n:ℕ):
    ‖iteratedFDeriv ℝ n (fun z=>f (q+r•z)) y‖≤r^n*‖iteratedFDeriv ℝ n f (q+r•y)‖:=by
  let P:SpaceModel→L[ℝ]SpaceModel:=r • ContinuousLinearMap.id ℝ SpaceModel
  let T:SpaceModel→SpaceModel:=fun z=>q+z
  let U:=T ⁻¹' O
  have Uo:IsOpen U:=Oo.preimage (continuous_const.add continuous_id)
  have Uy:P y∈U:=hy
  have Yo:IsOpen (P ⁻¹' U):=Uo.preimage P.continuous
  have Ft:ContDiffOn ℝ ∞ (f∘T) U:=fs.comp
    (contDiff_const.add contDiff_id).contDiffOn (fun _ h=>h)
  have D:=P.iteratedFDerivWithin_comp_right Ft Uo.uniqueDiffOn Yo.uniqueDiffOn Uy (show (n:ℕ∞ω)≤∞ by simp)
  rw [(iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) n Yo) Uy,(iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) n Uo) Uy] at D
  have T' : iteratedFDeriv ℝ n (f∘T) (P y)=iteratedFDeriv ℝ n f (q+r•y):=
    iteratedFDeriv_comp_add_left n q (P y)
  rw [T'] at D
  change ‖iteratedFDeriv ℝ n ((f∘T)∘P) y‖≤_
  rw [D]
  have B:= (iteratedFDeriv ℝ n f (q+r•y)).norm_compContinuousLinearMap_le
    (fun _ : Fin n=>P)
  have Pn:‖P‖≤r:=by
    apply P.opNorm_le_bound rp
    intro x
    change ‖r•x‖≤r*‖x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg rp]
  have Q:=pow_le_pow_left₀ (norm_nonneg P) Pn n
  have B' : ‖(iteratedFDeriv ℝ n f (q+r•y)).compContinuousLinearMap
      (fun _ : Fin n => P)‖ ≤ ‖iteratedFDeriv ℝ n f (q+r•y)‖ * ‖P‖ ^ n := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using B
  apply B'.trans
  rw [mul_comm (r ^ n)]
  exact mul_le_mul_of_nonneg_left Q (norm_nonneg _)

set_option maxHeartbeats 0 in
/-- On every fixed compact positive parameter band, all four actual
comparison ruler factors share a true upper bound. This is the very
same normalizer that turns the physical flat endpoint into the unit
Cartesian Minkowski matrix. -/
theorem c30rTod5_the_actual_four_harmonic_comparison_rulers_are_uniformly_positive_and_bounded_on_any_fixed_positive_band
    (δ:ℝ)(dp:0<δ)(d1:δ≤1):
    let u (s:ℝ)(i:Ix4):=c30rAFSharpLengthUnit s*c30rAFSharpUnit s i
    ∃C≥1,∀s∈Icc δ (1:ℝ),∀i:Ix4,0<u s i ∧ u s i≤C:=by
  intro u
  let M:=c30rTod5CanonicalUnitOuterCartesianModel
  let S:=Icc δ (1:ℝ)
  have normFlat (i : Ix4) : |(c30rTod5ActualTimeSpatialBlock (-1) (1 : Matrix Ix3 Ix3 ℝ)) i i| = 1 := by
    cases i using Fin.cases
    · norm_num [c30rTod5ActualTimeSpatialBlock]
    · simp [c30rTod5ActualTimeSpatialBlock]
  have normalized (s : ℝ) (hs : s ∈ S) (i : Ix4) : |u s i * u s i * M s i i| = 1 := by
    rw [c30rTod5_the_literal_outer_cap_in_its_actual_parameter_units_is_the_same_normalized_flat_model
      s (dp.trans_le hs.1) hs.2 i i]
    exact normFlat i
  have positive (s : ℝ) (hs : s ∈ S) (i : Ix4) : 0 < |M s i i| := by
    apply abs_pos.mpr
    intro hk
    have c := normalized s hs i
    rw [hk, mul_zero, abs_zero] at c
    norm_num at c
  have mc:=c30rTod5_the_true_cartesian_outer_canonical_model_is_continuous_on_each_positive_parameter_band δ dp
  have ac(i:Ix4):ContinuousOn (fun s=>|M s i i|) S:=
    ((continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn mc)).abs
  have Sc:IsCompact S:=isCompact_Icc
  have Sn:S.Nonempty:=⟨δ,le_rfl,d1⟩
  have pick(i:Ix4):∃ s∈S,∀t∈S,|M s i i|≤|M t i i|:=Sc.exists_isMinOn Sn (ac i)
  choose q qS qm using pick
  let C:=1+∑i:Ix4,(|M (q i) i i|)⁻¹
  have hpos (i : Ix4) : 0 < |M (q i) i i| := positive _ (qS i) _
  have term(i:Ix4):0≤(|M (q i) i i|)⁻¹:=inv_nonneg.mpr (hpos i).le
  refine ⟨C,le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>term i),?_⟩
  intro s hs i
  have sp:=dp.trans_le hs.1
  have ell:= (c30r_real_sharp_length_unit_is_actual_normalizer s sp hs.2).1
  have ip:0<u s i:=by
    apply mul_pos (zero_lt_one.trans_le ell)
    cases i using Fin.cases
    · change 0<2*s/(1+s)
      positivity
    · simp [c30rAFSharpUnit,Fin.succ_ne_zero]
  have eu := normalized s hs i
  rw [abs_mul,abs_of_pos (mul_pos ip ip),←pow_two] at eu
  have sq:(u s i)^2≤(|M (q i) i i|)⁻¹:=by
    rw [←one_div]
    apply (le_div_iff₀ (hpos i)).mpr
    exact (mul_le_mul_of_nonneg_left (qm i s hs) (sq_nonneg _)).trans_eq eu
  have ci:(|M (q i) i i|)⁻¹≤C:=
    (Finset.single_le_sum (fun j _=>term j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨ip,?_⟩
  by_cases u1:u s i≤1
  · exact u1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun a _=>term a))
  · have e:u s i≤(u s i)^2:=by nlinarith only [mul_nonneg ip.le (sub_nonneg.mpr (le_of_not_ge u1))]
    exact e.trans (sq.trans ci)

set_option maxHeartbeats 0 in
/-- The current physical matrix at a genuine recentered point has
one comparison reserve on the entire Cartesian buffer, for all
parameters before the actual graph is chosen. The true ambient
derivative rate is linear in the inverse physical center radius. -/
theorem c30rTod5_each_fixed_positive_parameter_band_has_one_real_normalized_cartesian_far_room_with_uniform_small_actual_spatial_derivatives
    {M V:Type*}[TopologicalSpace M][TopologicalSpace V]
    [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel V][IsManifold STModel ∞ M][IsManifold CutModel ∞ V]
    {H:ClassificationInput (M:=M) (S:=V)} {τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)(η:ℝ)(ηp:0<η)(n:ℕ)(np:0<n):
    let X:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
    let G:=fun (s:ℝ)(y:SpaceModel)=>restMassActualNativeSpacetimeTensorPull X
      (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let u:=fun (s:ℝ)(i:Ix4)=>c30rAFSharpLengthUnit s*c30rAFSharpUnit s i
    let K:=ball (0:SpaceModel) 64
    ∃R≥1,∃A≥0,∀q:SpaceModel,R<‖q‖→∀s∈Icc δ (1:ℝ),
      let F:=actualGraphOuterDilation q (‖q‖/128)
      let G₀:=fun x:SpaceModel=>fun i j:Ix4=>u s i*u s j*G s (F x) i j
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun x=>G₀ x i j) K) ∧
      ∀x∈K,∀i j:Ix4,
        |G₀ x i j-(c30rTod5ActualTimeSpatialBlock (-1) (1:Matrix Ix3 Ix3 ℝ)) i j|<η ∧
        ‖iteratedFDeriv ℝ n (fun x=>G₀ x i j) x‖≤A/‖q‖:=by
  classical
  intro X G u K
  obtain ⟨C,C1,CU⟩:=c30rTod5_the_actual_four_harmonic_comparison_rulers_are_uniformly_positive_and_bounded_on_any_fixed_positive_band δ dp d1
  have Cp:0<C:=zero_lt_one.trans_le C1
  let tol : ℝ := η / (C ^ (2 : ℕ))
  have tolp : 0 < tol := div_pos ηp (pow_pos Cp 2)
  obtain ⟨T,_,close⟩ :=
    c30rTod2_the_same_unit_ADM_harmonic_writer_has_its_true_four_matrix_uniformly_close_to_the_original_positive_band_model
      N Qe unit qa qb qψ k eAF B AF δ tol dp tolp
  have each(i j:Ix4):=c30rTod5_the_same_original_sharp_cartesian_four_matrix_is_smooth_and_keeps_its_measured_uniform_spatial_derivative_rate_at_every_positive_order
    N Qe unit qa qb qψ k eAF B AF δ dp i j n np
  choose L L1 A A0 pay using each
  let S:=max T (∑i:Ix4,∑j:Ix4,L i j)
  let P:=∑i:Ix4,∑j:Ix4,A i j
  have rp(i j:Ix4):L i j≤S:=
    ((Finset.single_le_sum (fun j _=>zero_le_one.trans (L1 i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>zero_le_one.trans (L1 i j))) (Finset.mem_univ i))).trans (le_max_right _ _)
  have ap(i j:Ix4):A i j≤P:=
    (Finset.single_le_sum (fun j _=>A0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>A0 i j)) (Finset.mem_univ i))
  have P0:0≤P:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>A0 i j))
  have S1:1≤S:=(L1 0 0).trans (rp 0 0)
  refine ⟨2*S,by linarith only [S1],C ^ 2*(2*P),by positivity,?_⟩
  intro q hq s hs F G₀
  have qp:0<‖q‖:=by linarith only [hq,S1]
  let e:=‖q‖/128
  have ep:0<e:=div_pos qp (by norm_num)
  have wid(x:SpaceModel)(hx:x∈K):‖q‖/2<‖F x‖:=by
    have xn:‖x‖<(64:ℝ):=by simpa only [K,mem_ball,dist_zero_right] using hx
    have eq:q=F x-e•x:=by change q=q+e•x-e•x;abel
    have tri:‖q‖≤‖F x‖+e*‖x‖:=by
      conv_lhs=>rw [eq]
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos ep] using norm_sub_le (F x) (e•x)
    have U:e*‖x‖<‖q‖/2:=calc
      _<e*64:=mul_lt_mul_of_pos_left xn ep
      _=_:=by dsimp only [e];ring
    linarith only [tri,U]
  have far(x:SpaceModel)(hx:x∈K):S<‖F x‖:=(show S<‖q‖/2 by linarith only [hq]).trans (wid x hx)
  have fc:ContDiff ℝ ∞ F:=contDiff_const.add (contDiff_id.const_smul e)
  have gc(i j:Ix4):ContDiffOn ℝ ∞ (fun x=>G s (F x) i j) K:=
    (pay i j s hs).1.comp fc.contDiffOn (fun x hx=>(rp i j).trans_lt (far x hx))
  refine ⟨fun i j=>contDiffOn_const.mul (gc i j),?_⟩
  intro x hx i j
  have xp:0<‖F x‖:=(zero_lt_one.trans_le S1).trans (far x hx)
  let v:=u s i*u s j
  have vp:0<v:=mul_pos (CU s hs i).1 (CU s hs j).1
  have vb:v≤C ^ 2:=by rw [pow_two];exact mul_le_mul (CU s hs i).2 (CU s hs j).2 (CU s hs j).1.le Cp.le
  let M:=c30rTod5CanonicalUnitOuterCartesianModel s
  have h₀:dist (G s (F x)) M<η/C ^ 2:=close (F x) ((le_max_left _ _).trans_lt (far x hx)) s hs
  have hz:‖G s (F x)-M‖<η/C ^ 2:=by rwa [←dist_eq_norm]
  have ee:|G s (F x) i j-M i j|<η/C ^ 2:=
    (show |G s (F x) i j-M i j|≤‖G s (F x)-M‖ by
       simpa only [Matrix.sub_apply,Real.norm_eq_abs] using
         ((Matrix.norm_le_iff (norm_nonneg (G s (F x)-M))).mp le_rfl i j)).trans_lt hz
  have flat:=c30rTod5_the_literal_outer_cap_in_its_actual_parameter_units_is_the_same_normalized_flat_model s (dp.trans_le hs.1) hs.2 i j
  constructor
  · change |v*G s (F x) i j-_|<η
    rw [←flat,←mul_sub,abs_mul,abs_of_pos vp]
    calc
      _<v*(η/C ^ 2):=mul_lt_mul_of_pos_left ee vp
      _≤C ^ 2*(η/C ^ 2):=mul_le_mul_of_nonneg_right vb (by positivity)
      _ = η := by field_simp [Cp.ne']
  · let f:=fun y:SpaceModel=>G s y i j
    let W:=fun y:SpaceModel=>f (F y)
    let Ls:ℝ→L[ℝ]ℝ:=v • ContinuousLinearMap.id ℝ ℝ
    have b:‖Ls‖≤C ^ 2:=by
      apply Ls.opNorm_le_bound (by positivity)
      intro t
      change ‖v • t‖≤C ^ 2*‖t‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos vp]
      exact mul_le_mul_of_nonneg_right vb (norm_nonneg _)
    have wf:ContDiffAt ℝ ∞ W x:=(gc i j).contDiffAt (isOpen_ball.mem_nhds hx)
    have l:‖iteratedFDeriv ℝ n (Ls∘W) x‖≤‖Ls‖*‖iteratedFDeriv ℝ n W x‖:=
      Ls.norm_iteratedFDeriv_comp_left wf (by simp)
    have clos:‖iteratedFDeriv ℝ n W x‖≤e^n*‖iteratedFDeriv ℝ n f (F x)‖:=
      c30rTod5_a_true_cartesian_translation_and_dilation_at_its_own_open_point_keep_the_exact_derivative_norm_price
        f (restActualExteriorOpen (L i j)) (rest_actual_exterior_isOpen _) (pay i j s hs).1 q x e ep.le ((rp i j).trans_lt (far x hx)) n
    have g:‖iteratedFDeriv ℝ n f (F x)‖≤P/‖F x‖^(n+1):=
      ((pay i j s hs).2 (F x) ((rp i j).trans_lt (far x hx))).trans (div_le_div_of_nonneg_right (ap i j) (by positivity))
    have er:e≤‖F x‖:=(show e≤‖q‖/2 by dsimp only [e];linarith only [qp]).trans (wid x hx).le
    have wx:‖iteratedFDeriv ℝ n W x‖≤2*P/‖q‖:=calc
      _≤e^n*‖iteratedFDeriv ℝ n f (F x)‖:=clos
      _≤e^n*(P/‖F x‖^(n+1)):=mul_le_mul_of_nonneg_left g (by positivity)
      _≤‖F x‖^n*(P/‖F x‖^(n+1)):=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ep.le er _) (by positivity)
      _=P/‖F x‖:=by rw [pow_succ];field_simp
      _≤P/(‖q‖/2):=div_le_div_of_nonneg_left P0 (half_pos qp) (wid x hx).le
      _=2*P/‖q‖:=by field_simp
    change ‖iteratedFDeriv ℝ n (Ls∘W) x‖≤_
    exact l.trans ((mul_le_mul b wx (norm_nonneg _) (by positivity)).trans_eq (by ring))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_fixed_positive_parameter_band_has_one_real_normalized_cartesian_far_room_with_uniform_small_actual_spatial_derivatives
