// Lean compiler output
// Module: ThreeRows.Step
// Imports: public import Init public meta import Init public import ThreeRows.Three public import Mathlib.Combinatorics.SimpleGraph.Maps
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lp_mathlib_Fin_succAbove___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph___redArg();
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift___redArg(lean_object* v_p_1_, lean_object* v_w_2_){
_start:
{
lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_12_; 
v_fst_3_ = lean_ctor_get(v_w_2_, 0);
v_snd_4_ = lean_ctor_get(v_w_2_, 1);
v_isSharedCheck_12_ = !lean_is_exclusive(v_w_2_);
if (v_isSharedCheck_12_ == 0)
{
v___x_6_ = v_w_2_;
v_isShared_7_ = v_isSharedCheck_12_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_snd_4_);
lean_inc(v_fst_3_);
lean_dec(v_w_2_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_12_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v___x_8_; lean_object* v___x_10_; 
v___x_8_ = lp_mathlib_Fin_succAbove___redArg(v_p_1_, v_fst_3_);
lean_dec(v_fst_3_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 0, v___x_8_);
v___x_10_ = v___x_6_;
goto v_reusejp_9_;
}
else
{
lean_object* v_reuseFailAlloc_11_; 
v_reuseFailAlloc_11_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_11_, 0, v___x_8_);
lean_ctor_set(v_reuseFailAlloc_11_, 1, v_snd_4_);
v___x_10_ = v_reuseFailAlloc_11_;
goto v_reusejp_9_;
}
v_reusejp_9_:
{
return v___x_10_;
}
}
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift___redArg___boxed(lean_object* v_p_13_, lean_object* v_w_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = lp_ThreeRows_ThreeRows_lift___redArg(v_p_13_, v_w_14_);
lean_dec(v_p_13_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift(lean_object* v_n_16_, lean_object* v_V_17_, lean_object* v_p_18_, lean_object* v_w_19_){
_start:
{
lean_object* v_fst_20_; lean_object* v_snd_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_29_; 
v_fst_20_ = lean_ctor_get(v_w_19_, 0);
v_snd_21_ = lean_ctor_get(v_w_19_, 1);
v_isSharedCheck_29_ = !lean_is_exclusive(v_w_19_);
if (v_isSharedCheck_29_ == 0)
{
v___x_23_ = v_w_19_;
v_isShared_24_ = v_isSharedCheck_29_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_snd_21_);
lean_inc(v_fst_20_);
lean_dec(v_w_19_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_29_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v___x_25_; lean_object* v___x_27_; 
v___x_25_ = lp_mathlib_Fin_succAbove___redArg(v_p_18_, v_fst_20_);
lean_dec(v_fst_20_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 0, v___x_25_);
v___x_27_ = v___x_23_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v___x_25_);
lean_ctor_set(v_reuseFailAlloc_28_, 1, v_snd_21_);
v___x_27_ = v_reuseFailAlloc_28_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
return v___x_27_;
}
}
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_lift___boxed(lean_object* v_n_30_, lean_object* v_V_31_, lean_object* v_p_32_, lean_object* v_w_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = lp_ThreeRows_ThreeRows_lift(v_n_30_, v_V_31_, v_p_32_, v_w_33_);
lean_dec(v_p_32_);
lean_dec(v_n_30_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph___redArg(){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = lean_box(0);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph___redArg___boxed(lean_object* v___dummy_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = lp_ThreeRows_ThreeRows_restGraph___redArg();
return v_res_38_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph(lean_object* v_n_39_, lean_object* v_V_40_, lean_object* v_G_41_, lean_object* v_p_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = lean_box(0);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_restGraph___boxed(lean_object* v_n_44_, lean_object* v_V_45_, lean_object* v_G_46_, lean_object* v_p_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = lp_ThreeRows_ThreeRows_restGraph(v_n_44_, v_V_45_, v_G_46_, v_p_47_);
lean_dec(v_p_47_);
lean_dec(v_n_44_);
return v_res_48_;
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_ThreeRows_ThreeRows_Three(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Combinatorics_SimpleGraph_Maps(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_ThreeRows_ThreeRows_Step(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_ThreeRows_ThreeRows_Three(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Combinatorics_SimpleGraph_Maps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_ThreeRows_ThreeRows_Step(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_ThreeRows_ThreeRows_Three(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Combinatorics_SimpleGraph_Maps(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ThreeRows_ThreeRows_Step(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_ThreeRows_ThreeRows_Three(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Combinatorics_SimpleGraph_Maps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_ThreeRows_ThreeRows_Step(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_ThreeRows_ThreeRows_Step(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_ThreeRows_ThreeRows_Step(builtin);
}
#ifdef __cplusplus
}
#endif
