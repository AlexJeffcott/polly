declare module "*.wasm" {
  const url: string;
  // eslint-disable-next-line import/no-default-export -- TypeScript module declarations for asset imports require default export.
  export default url;
}
