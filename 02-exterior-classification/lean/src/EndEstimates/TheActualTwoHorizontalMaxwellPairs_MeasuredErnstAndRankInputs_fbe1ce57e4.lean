import C30RTod6TheSameActualFaradayAndStationaryFieldInTheTrueOrientedEndRoomSupplyAllSpatialJetsOfBothHodgeAndCorrectedKomarTensors
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap Tod3.Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace C30RTod6EndFieldJets
variable {ι X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    {l:Filter ι}{O K:Set X}
theorem complexOfRows {a b:ι→X→ℝ}
    (ha:C30RTod6EndFieldJets l O K a)(hb:C30RTod6EndFieldJets l O K b)(op:IsOpen O)(ko:K⊆O):
    C30RTod6EndFieldJets l O K (fun t y=>Complex.mk (a t y) (b t y)) :=
  (ha.pair hb op ko).readAll op ko _ Complex.equivRealProdCLM.symm.contDiff
theorem complexMul {a b:ι→X→ℂ}
    (ha:C30RTod6EndFieldJets l O K a)(hb:C30RTod6EndFieldJets l O K b)(op:IsOpen O)(ko:K⊆O):
    C30RTod6EndFieldJets l O K (fun t y=>a t y*b t y) :=
  (ha.pair hb op ko).readAll op ko _ (contDiff_fst.mul contDiff_snd)
theorem complexSub {a b:ι→X→ℂ}
    (ha:C30RTod6EndFieldJets l O K a)(hb:C30RTod6EndFieldJets l O K b)(op:IsOpen O)(ko:K⊆O):
    C30RTod6EndFieldJets l O K (fun t y=>a t y-b t y) :=
  (ha.pair hb op ko).readAll op ko _ (contDiff_fst.sub contDiff_snd)
theorem complexGuardedInverse {a:ι→X→ℂ}(ha:C30RTod6EndFieldJets l O K a)(op:IsOpen O)(ko:K⊆O)
    (d:ℝ)(dp:0<d)(gap:∀t y,y∈O→d≤(a t y).re):
    C30RTod6EndFieldJets l O K (fun t y=>(a t y)⁻¹) := by
  obtain ⟨B,Bp,bound⟩:=ha.2 0
  let room:Set ℂ:={z|0<z.re}
  let cap:Set ℂ:=closedBall 0 B ∩ {z|d≤z.re}
  have uo:IsOpen room:=isOpen_lt continuous_const Complex.continuous_re
  have cc:IsCompact cap:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have inn:cap⊆room:=fun z hz=>dp.trans_le hz.2
  have sm:ContDiffOn ℝ ∞ (fun z:ℂ=>z⁻¹) room:=contDiffOn_id.fun_inv (by
    intro z (hz:0<z.re) h;change z=0 at h;subst z;exact (lt_irrefl _ hz))
  apply ha.read op ko _ room cap uo cc inn sm (fun t y hy=>dp.trans_le (gap t y hy))
  filter_upwards [bound] with t ht y hy
  exact ⟨by simpa only [mem_closedBall,dist_zero_right,norm_iteratedFDeriv_zero] using ht y hy,gap t y (ko hy)⟩
theorem realGuardedInverse {a:ι→X→ℝ}(ha:C30RTod6EndFieldJets l O K a)(op:IsOpen O)(ko:K⊆O)
    (d:ℝ)(dp:0<d)(gap:∀t y,y∈O→d≤a t y):
    C30RTod6EndFieldJets l O K (fun t y=>(a t y)⁻¹) := by
  obtain ⟨B,Bp,bound⟩:=ha.2 0
  let cap:Set ℝ:=closedBall 0 B ∩ Ici d
  apply ha.read op ko (fun z:ℝ=>z⁻¹) (Ioi 0) cap isOpen_Ioi ((isCompact_closedBall _ _).inter_right isClosed_Ici)
      (fun z hz=>dp.trans_le hz.2) (contDiffOn_id.fun_inv (fun z (hz:0<z)=>hz.ne')) (fun t y hy=>dp.trans_le (gap t y hy))
  filter_upwards [bound] with t ht y hy
  exact ⟨by simpa only [mem_closedBall,dist_zero_right,norm_iteratedFDeriv_zero] using ht y hy,gap t y (ko hy)⟩

end C30RTod6EndFieldJets
/-- On the actual graph, presume the values of the four corrected physical
forms on the two genuine rank columns. Exactly the projective Maxwell
pairs and both Dirac flux forms of M107, and the shift covector, have all
spatial derivatives bounded. The only inverses are the guarded q and U. -/
theorem c30rTod6_the_two_original_horizontal_projective_Maxwell_pairs_and_their_actual_curvature_electric_and_stationary_rows_keep_all_the_measured_spatial_derivatives
    {ι X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](l:Filter ι)(O K:Set X)(op:IsOpen O)(ko:K⊆O)
    (U φ:ι→X→ℂ)(q Tleg:ι→X→ℝ)(f:Ix4→ι→X→ℝ)
    (us:C30RTod6EndFieldJets l O K U)(ps:C30RTod6EndFieldJets l O K φ)
    (qs:C30RTod6EndFieldJets l O K q)(ts:C30RTod6EndFieldJets l O K Tleg)
    (fs:∀i,C30RTod6EndFieldJets l O K (f i))
    (guard:∀t y,y∈O→(1:ℝ)/4≤(U t y).re ∧ (1:ℝ)/2≤q t y):
    let Z₂:=fun t y=> -(star (U t y)/(2*U t y))*Complex.mk (f 2 t y) (f 3 t y)
    let Z₁:=fun t y=>star (U t y)*Complex.mk (f 0 t y) (f 1 t y)-φ t y*Z₂ t y
    let Ω:=fun t y=> -(2*Complex.normSq (U t y)/q t y)*
      ((Z₂ t y).re+(φ t y/U t y).re*(Z₁ t y).re+(φ t y/U t y).im*(Z₁ t y).im)
    let β:=fun t y=>(Z₂ t y).im-(((-(1-U t y))/U t y).im/2)*Ω t y
    C30RTod6EndFieldJets l O K Z₁ ∧ C30RTod6EndFieldJets l O K Z₂ ∧ C30RTod6EndFieldJets l O K Ω ∧
      C30RTod6EndFieldJets l O K β ∧ C30RTod6EndFieldJets l O K (fun t y=>Tleg t y/q t y) :=by
  intro Z₂ Z₁ Ω β
  have conjU:=us.readAll op ko (fun z:ℂ=>star z) Complex.conjCLE.contDiff
  have inv:=us.complexGuardedInverse op ko (1/4) (by norm_num) (fun t y hy=>(guard t y hy).1)
  have invQ:=qs.realGuardedInverse op ko (1/2) (by norm_num) (fun t y hy=>(guard t y hy).2)
  have μ:C30RTod6EndFieldJets l O K (fun t y=> -(star (U t y)/(2*U t y))) :=by
    have a:ContDiff ℝ ∞ (fun z:ℂ=> -(z/2)):=contDiff_id.div_const _ |>.neg
    have b:=(conjU.readAll op ko _ a).complexMul inv op ko
    exact b.eqOn op ko (fun t y _=>by simp only [Function.comp_apply,div_eq_mul_inv,_root_.mul_inv_rev,neg_mul];ring)
  have z₂:C30RTod6EndFieldJets l O K Z₂:=μ.complexMul ((fs 2).complexOfRows (fs 3) op ko) op ko
  have z₁:C30RTod6EndFieldJets l O K Z₁:=
    ((conjU.complexMul ((fs 0).complexOfRows (fs 1) op ko) op ko).complexSub (ps.complexMul z₂ op ko) op ko)
  have w:C30RTod6EndFieldJets l O K (fun t y=>φ t y/U t y):=by
    simpa only [div_eq_mul_inv] using ps.complexMul inv op ko
  have reP {g:ι→X→ℂ}(hh:C30RTod6EndFieldJets l O K g):C30RTod6EndFieldJets l O K (fun t y=>(g t y).re):=
    hh.readAll op ko _ Complex.reCLM.contDiff
  have imP {g:ι→X→ℂ}(hh:C30RTod6EndFieldJets l O K g):C30RTod6EndFieldJets l O K (fun t y=>(g t y).im):=
    hh.readAll op ko _ Complex.imCLM.contDiff
  have normSqP:C30RTod6EndFieldJets l O K (fun t y=>Complex.normSq (U t y)):=by
    simpa only [Complex.normSq_apply] using (((reP us).mul (reP us) op ko).add ((imP us).mul (imP us) op ko) op ko)
  have wf:C30RTod6EndFieldJets l O K (fun t y=> -(2*Complex.normSq (U t y)/q t y)):=by
    have neg2:ContDiff ℝ ∞ (fun x:ℝ=> -(2*x)) := (contDiff_const.mul contDiff_id).neg
    convert (normSqP.readAll op ko _ neg2).mul invQ op ko using 1 <;> simp only [Function.comp_apply,div_eq_mul_inv,neg_mul]
  have om:C30RTod6EndFieldJets l O K Ω:=
    wf.mul (((reP z₂).add ((reP w).mul (reP z₁) op ko) op ko).add ((imP w).mul (imP z₁) op ko) op ko) op ko
  have rr:C30RTod6EndFieldJets l O K (fun t y=>((-(1-U t y))/U t y).im/2):=by
    have na:ContDiff ℝ ∞ (fun z:ℂ=> -(1-z)) := (contDiff_const.sub contDiff_id).neg
    have vs:= (us.readAll op ko _ na).complexMul inv op ko
    have half:ContDiff ℝ ∞ (fun x:ℝ=>x/2):=contDiff_id.div_const 2
    apply ((imP vs).readAll op ko _ half).eqOn op ko
    intro t y _
    simp only [Function.comp_apply,div_eq_mul_inv]
  refine ⟨z₁,z₂,om,(imP z₂).sub (rr.mul om op ko) op ko,?_⟩
  simpa only [div_eq_mul_inv] using ts.mul invQ op ko

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod6EndFieldJets.complexGuardedInverse
#print axioms EMClassification.Tod4.c30rTod6_the_two_original_horizontal_projective_Maxwell_pairs_and_their_actual_curvature_electric_and_stationary_rows_keep_all_the_measured_spatial_derivatives
