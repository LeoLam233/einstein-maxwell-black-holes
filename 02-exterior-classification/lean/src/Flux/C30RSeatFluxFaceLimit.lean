import _native_ldh_flux_15.C30RSeatFluxEnds
/-! A finite face is not an interior point at which the strictly positive
lapse is zero. These are limits taken from the genuine physical side:
mc = B + aB₁ − jE₁ supplies the normal curvature trace, instead of
assuming a tangential switched current or a zero limiting flux. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function PairedGeometry SpinEnd SwitchedFlux EMClassification.PairedFlux
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem inward_face_trace_from_genuine_fields
    {Y:Type*} {F:Filter Y}
    (s:Y→ActualPairSlot) (e X ν:Y→V3) (b v w:Y→ℝ)
    (ν₀ e₀ X₀:V3) (m a j e₁ b₁ mag b₀ u:ℝ)
    (mpos:0<m) (mlim:Tendsto (fun y=>(s y).m) F (𝓝 m))
    (alim:Tendsto (fun y=>(s y).a) F (𝓝 a)) (jlim:Tendsto (fun y=>(s y).j) F (𝓝 j))
    (nl:Tendsto (fun y=>(s y).n) F (𝓝 0))
    (firstElectric:Tendsto (fun y=>(s y).E₁) F (𝓝 (e₁ • ν₀)))
    (firstMagnetic:Tendsto (fun y=>(s y).B₁) F (𝓝 (b₁ • ν₀)))
    (secondMagnetic:Tendsto (fun y=>(s y).magnetic) F (𝓝 (mag • ν₀)))
    (el:Tendsto e F (𝓝 e₀)) (xl:Tendsto X F (𝓝 X₀)) (bl:Tendsto b F (𝓝 b₀))
    (normlim:Tendsto ν F (𝓝 ν₀)) (vlim:Tendsto v F (𝓝 u)) (wlim:Tendsto w F (𝓝 u)) :
    let c₀:=((mag+a*b₁-j*e₁)/m) • ν₀
    Tendsto (fun y=>(s y).c) F (𝓝 c₀) ∧
    Tendsto (fun y=>(s y).t) F (𝓝 0) ∧
    Tendsto (fun y=>testCurrent (s y) (e y) (X y) (b y) (v y) (w y)) F
      (𝓝 (-((u^2+u^2) • cross3 X₀ c₀))) ∧
    Tendsto (fun y=>dot3 (ν y) (testCurrent (s y) (e y) (X y) (b y) (v y) (w y))) F (𝓝 0) := by
  intro c₀
  have cq (y:Y) : (s y).c=(s y).m⁻¹ • ((s y).magnetic+
      ((s y).a • (s y).B₁-(s y).j • (s y).E₁)) := by
    rw [(s y).B_exact]
    unfold qRaw
    rw [sub_add_cancel,smul_smul,inv_mul_cancel₀ (s y).m_pos.ne',one_smul]
  have cl:Tendsto (fun y=>(s y).c) F (𝓝 c₀) := by
    have z:=(mlim.inv₀ mpos.ne').smul (secondMagnetic.add ((alim.smul firstMagnetic).sub (jlim.smul firstElectric)))
    have x : m⁻¹ • (mag • ν₀+(a • b₁ • ν₀-j • e₁ • ν₀))=c₀ := by
      funext i
      simp only [c₀,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,div_eq_mul_inv]
      ring
    rw [x] at z
    exact z.congr (fun y=>(cq y).symm)
  have tl:Tendsto (fun y=>(s y).t) F (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nl
    · exact Eventually.of_forall (fun y=>(actual_physical_slot_threshold_below_one (s y)).1)
    · exact Eventually.of_forall (fun y=>by
        have ha := mul_le_mul_of_nonneg_left (s y).δ_lt.le (s y).lapse_nonneg
        have hb := mul_nonneg (s y).lapse_nonneg (s y).δ_pos.le
        unfold ActualPairSlot.t ActualPairSlot.σ
        linarith only [ha,hb])
  have crossl:Tendsto (fun y=>cross3 (X y) (s y).c) F (𝓝 (cross3 X₀ c₀)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have xx:=tendsto_pi_nhds.mp xl
    have cc:=tendsto_pi_nhds.mp cl
    fin_cases i
    · exact ((xx 1).mul (cc 2)).sub ((xx 2).mul (cc 1))
    · exact ((xx 2).mul (cc 0)).sub ((xx 0).mul (cc 2))
    · exact ((xx 0).mul (cc 1)).sub ((xx 1).mul (cc 0))
  have esp:=el.sub ((bl.div_const 2).smul cl)
  have en:Tendsto (fun y=>EStar (s y) (e y) (b y)) F (𝓝 (e₀-(b₀/2) • c₀)):=esp
  have vl:=vlim.pow 2
  have wl:=wlim.pow 2
  have hi:=((vl.sub wl).max (tl.mul (vl.add wl))).const_mul (2:ℝ)
  have whole:=(hi.smul en).sub ((vl.add wl).smul crossl)
  have current : Tendsto (fun y=>testCurrent (s y) (e y) (X y) (b y) (v y) (w y)) F
      (𝓝 (-((u^2+u^2) • cross3 X₀ c₀))) := by
    simpa only [testCurrent,sub_self,zero_mul,max_self,mul_zero,zero_smul,zero_sub] using whole
  have no : dot3 ν₀ (-((u^2+u^2) • cross3 X₀ c₀))=0 := by
    simp [c₀,dot3,cross3,Pi.smul_apply,smul_eq_mul]
    ring
  have a:=tendsto_pi_nhds.mp normlim
  have z:=tendsto_pi_nhds.mp current
  have q: Tendsto (fun y=>dot3 (ν y) (testCurrent (s y) (e y) (X y) (b y) (v y) (w y))) F
      (𝓝 (dot3 ν₀ (-((u^2+u^2) • cross3 X₀ c₀)))) :=
    (((a 0).mul (z 0)).add ((a 1).mul (z 1))).add ((a 2).mul (z 2))
  rw [no] at q
  exact ⟨cl,tl,current,q⟩

#print axioms inward_face_trace_from_genuine_fields
end
end EMClassification.Tod3.C30RSeatFlux
