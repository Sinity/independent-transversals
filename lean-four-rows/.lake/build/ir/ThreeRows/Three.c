// Lean compiler output
// Module: ThreeRows.Three
// Imports: public import Init public meta import Init public import ThreeRows.Links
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__1(lean_object*);
static const lean_closure_object lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__0 = (const lean_object*)&lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__0_value;
static const lean_closure_object lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__1 = (const lean_object*)&lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__1_value;
static const lean_ctor_object lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__0_value),((lean_object*)&lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__1_value)}};
static const lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__2 = (const lean_object*)&lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__2_value;
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg();
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___boxed(lean_object*);
static lean_once_cell_t lp_ThreeRows_ThreeRows_tripleEquiv___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___closed__0;
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv(lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__0(lean_object* v_t_1_, lean_object* v_i_2_){
_start:
{
lean_object* v_zero_3_; uint8_t v_isZero_4_; 
v_zero_3_ = lean_unsigned_to_nat(0u);
v_isZero_4_ = lean_nat_dec_eq(v_i_2_, v_zero_3_);
if (v_isZero_4_ == 1)
{
lean_object* v_fst_5_; 
v_fst_5_ = lean_ctor_get(v_t_1_, 0);
lean_inc(v_fst_5_);
return v_fst_5_;
}
else
{
lean_object* v_one_6_; lean_object* v_n_7_; uint8_t v_isZero_8_; 
v_one_6_ = lean_unsigned_to_nat(1u);
v_n_7_ = lean_nat_sub(v_i_2_, v_one_6_);
v_isZero_8_ = lean_nat_dec_eq(v_n_7_, v_zero_3_);
if (v_isZero_8_ == 1)
{
lean_object* v_snd_9_; lean_object* v_fst_10_; 
lean_dec(v_n_7_);
v_snd_9_ = lean_ctor_get(v_t_1_, 1);
v_fst_10_ = lean_ctor_get(v_snd_9_, 0);
lean_inc(v_fst_10_);
return v_fst_10_;
}
else
{
lean_object* v_n_11_; uint8_t v_isZero_12_; lean_object* v_snd_13_; lean_object* v_snd_14_; 
v_n_11_ = lean_nat_sub(v_n_7_, v_one_6_);
lean_dec(v_n_7_);
v_isZero_12_ = lean_nat_dec_eq(v_n_11_, v_zero_3_);
lean_dec(v_n_11_);
v_snd_13_ = lean_ctor_get(v_t_1_, 1);
v_snd_14_ = lean_ctor_get(v_snd_13_, 1);
lean_inc(v_snd_14_);
return v_snd_14_;
}
}
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__0___boxed(lean_object* v_t_15_, lean_object* v_i_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__0(v_t_15_, v_i_16_);
lean_dec(v_i_16_);
lean_dec_ref(v_t_15_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___lam__1(lean_object* v_x_18_){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_19_ = lean_unsigned_to_nat(0u);
lean_inc_n(v_x_18_, 2);
v___x_20_ = lean_apply_1(v_x_18_, v___x_19_);
v___x_21_ = lean_unsigned_to_nat(1u);
v___x_22_ = lean_apply_1(v_x_18_, v___x_21_);
v___x_23_ = lean_unsigned_to_nat(2u);
v___x_24_ = lean_apply_1(v_x_18_, v___x_23_);
v___x_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_22_);
lean_ctor_set(v___x_25_, 1, v___x_24_);
v___x_26_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_26_, 0, v___x_20_);
lean_ctor_set(v___x_26_, 1, v___x_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg(){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = ((lean_object*)(lp_ThreeRows_ThreeRows_tripleEquiv___redArg___closed__2));
return v___x_33_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv___redArg___boxed(lean_object* v___dummy_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = lp_ThreeRows_ThreeRows_tripleEquiv___redArg();
return v_res_35_;
}
}
static lean_object* _init_lp_ThreeRows_ThreeRows_tripleEquiv___closed__0(void){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = lp_ThreeRows_ThreeRows_tripleEquiv___redArg();
return v___x_36_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows_ThreeRows_tripleEquiv(lean_object* v_V_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = lean_obj_once(&lp_ThreeRows_ThreeRows_tripleEquiv___closed__0, &lp_ThreeRows_ThreeRows_tripleEquiv___closed__0_once, _init_lp_ThreeRows_ThreeRows_tripleEquiv___closed__0);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter___redArg(lean_object* v_i_39_, lean_object* v_h__1_40_, lean_object* v_h__2_41_, lean_object* v_h__3_42_){
_start:
{
lean_object* v_zero_43_; uint8_t v_isZero_44_; 
v_zero_43_ = lean_unsigned_to_nat(0u);
v_isZero_44_ = lean_nat_dec_eq(v_i_39_, v_zero_43_);
if (v_isZero_44_ == 1)
{
lean_object* v___x_45_; lean_object* v___x_46_; 
lean_dec(v_h__3_42_);
lean_dec(v_h__2_41_);
v___x_45_ = lean_box(0);
v___x_46_ = lean_apply_1(v_h__1_40_, v___x_45_);
return v___x_46_;
}
else
{
lean_object* v_one_47_; lean_object* v_n_48_; uint8_t v_isZero_49_; 
lean_dec(v_h__1_40_);
v_one_47_ = lean_unsigned_to_nat(1u);
v_n_48_ = lean_nat_sub(v_i_39_, v_one_47_);
v_isZero_49_ = lean_nat_dec_eq(v_n_48_, v_zero_43_);
if (v_isZero_49_ == 1)
{
lean_object* v___x_50_; lean_object* v___x_51_; 
lean_dec(v_n_48_);
lean_dec(v_h__3_42_);
v___x_50_ = lean_box(0);
v___x_51_ = lean_apply_1(v_h__2_41_, v___x_50_);
return v___x_51_;
}
else
{
lean_object* v_n_52_; uint8_t v_isZero_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
lean_dec(v_h__2_41_);
v_n_52_ = lean_nat_sub(v_n_48_, v_one_47_);
lean_dec(v_n_48_);
v_isZero_53_ = lean_nat_dec_eq(v_n_52_, v_zero_43_);
lean_dec(v_n_52_);
v___x_54_ = lean_box(0);
v___x_55_ = lean_apply_1(v_h__3_42_, v___x_54_);
return v___x_55_;
}
}
}
}
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter___redArg___boxed(lean_object* v_i_56_, lean_object* v_h__1_57_, lean_object* v_h__2_58_, lean_object* v_h__3_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter___redArg(v_i_56_, v_h__1_57_, v_h__2_58_, v_h__3_59_);
lean_dec(v_i_56_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter(lean_object* v_motive_61_, lean_object* v_i_62_, lean_object* v_h__1_63_, lean_object* v_h__2_64_, lean_object* v_h__3_65_){
_start:
{
lean_object* v_zero_66_; uint8_t v_isZero_67_; 
v_zero_66_ = lean_unsigned_to_nat(0u);
v_isZero_67_ = lean_nat_dec_eq(v_i_62_, v_zero_66_);
if (v_isZero_67_ == 1)
{
lean_object* v___x_68_; lean_object* v___x_69_; 
lean_dec(v_h__3_65_);
lean_dec(v_h__2_64_);
v___x_68_ = lean_box(0);
v___x_69_ = lean_apply_1(v_h__1_63_, v___x_68_);
return v___x_69_;
}
else
{
lean_object* v_one_70_; lean_object* v_n_71_; uint8_t v_isZero_72_; 
lean_dec(v_h__1_63_);
v_one_70_ = lean_unsigned_to_nat(1u);
v_n_71_ = lean_nat_sub(v_i_62_, v_one_70_);
v_isZero_72_ = lean_nat_dec_eq(v_n_71_, v_zero_66_);
if (v_isZero_72_ == 1)
{
lean_object* v___x_73_; lean_object* v___x_74_; 
lean_dec(v_n_71_);
lean_dec(v_h__3_65_);
v___x_73_ = lean_box(0);
v___x_74_ = lean_apply_1(v_h__2_64_, v___x_73_);
return v___x_74_;
}
else
{
lean_object* v_n_75_; uint8_t v_isZero_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
lean_dec(v_h__2_64_);
v_n_75_ = lean_nat_sub(v_n_71_, v_one_70_);
lean_dec(v_n_71_);
v_isZero_76_ = lean_nat_dec_eq(v_n_75_, v_zero_66_);
lean_dec(v_n_75_);
v___x_77_ = lean_box(0);
v___x_78_ = lean_apply_1(v_h__3_65_, v___x_77_);
return v___x_78_;
}
}
}
}
LEAN_EXPORT lean_object* lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter___boxed(lean_object* v_motive_79_, lean_object* v_i_80_, lean_object* v_h__1_81_, lean_object* v_h__2_82_, lean_object* v_h__3_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = lp_ThreeRows___private_ThreeRows_Three_0__ThreeRows_tripleEquiv_match__1_splitter(v_motive_79_, v_i_80_, v_h__1_81_, v_h__2_82_, v_h__3_83_);
lean_dec(v_i_80_);
return v_res_84_;
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_ThreeRows_ThreeRows_Links(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_ThreeRows_ThreeRows_Three(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_ThreeRows_ThreeRows_Links(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_ThreeRows_ThreeRows_Three(uint8_t builtin) {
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
lean_object* initialize_ThreeRows_ThreeRows_Links(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ThreeRows_ThreeRows_Three(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_ThreeRows_ThreeRows_Links(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_ThreeRows_ThreeRows_Three(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_ThreeRows_ThreeRows_Three(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_ThreeRows_ThreeRows_Three(builtin);
}
#ifdef __cplusplus
}
#endif
